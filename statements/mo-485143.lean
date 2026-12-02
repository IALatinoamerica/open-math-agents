import Mathlib

/-!
# Positive solutions of a cyclic fractional equation

Source: https://mathoverflow.net/questions/485143
Credit: @IALatinoamerica

The source uses positive natural numbers in equation (1). Its condition on
generators is read as saying at least one rational generator is outside the
identity component. This is equivalent to the bounded oval containing a
rational point, since the identity component is a subgroup.
-/

namespace OMA.S_mo_485143

def curve (n : ℕ) : WeierstrassCurve ℝ where
  a₁ := -70 * (n : ℝ) - 12
  a₂ := -144 - 420 * (n : ℝ)
  a₃ := 29400 * (n : ℝ) ^ 2 + 5040 * (n : ℝ) - 9800
  a₄ := 117600 - 176400 * (n : ℝ) ^ 2
  a₆ := -16934400 + 25401600 * (n : ℝ) ^ 2 - 49392000 * (n : ℝ) +
    74088000 * (n : ℝ) ^ 3

/-- Completing the square in the Weierstrass equation gives this cubic in the
horizontal coordinate. The bounded oval lies between its two smallest roots. -/
def hasRationalPointOnOval (n : ℕ) : Prop :=
  let W := curve n
  let cubic (x : ℝ) := 4 * x ^ 3 + W.b₂ * x ^ 2 + 2 * W.b₄ * x + W.b₆
  ∃ x y : ℚ, W.toAffine.Equation (x : ℝ) (y : ℝ) ∧
    ∃ left middle right : ℝ,
      left < middle ∧ middle < right ∧
      cubic left = 0 ∧ cubic middle = 0 ∧ cubic right = 0 ∧
      left ≤ (x : ℝ) ∧ (x : ℝ) ≤ middle

theorem main : ∀ n : ℕ, 0 < n →
    (hasRationalPointOnOval n ↔
      ∃ a b c : ℕ, 0 < a ∧ 0 < b ∧ 0 < c ∧
        (a : ℚ) / (2 * (b : ℚ) + 3 * (c : ℚ)) +
          (b : ℚ) / (2 * (c : ℚ) + 3 * (a : ℚ)) +
          (c : ℚ) / (2 * (a : ℚ) + 3 * (b : ℚ)) = (n : ℚ)) := by
  sorry

end OMA.S_mo_485143
