import Langlands.Endoscopy.TwistedSpaceStatement

/-! # Conjugation and stabilizers in a left chart of a twisted space -/

namespace Langlands.Endoscopy.TwistedSpace

open TraceFormula

universe u v

variable {G : Type u} {X : Type v} [Group G] (B : TwistedSpace G X) (δ : X)

/-- The coordinate of `δg` in the chart at `δ` is `ad δ g`. -/
theorem right_eq_left_ad (g : G) : B.right δ g = B.left (B.ad δ g) δ :=
  ((B.chart δ).apply_symm_apply (B.right δ g)).symm

/-- Moving the origin by `a` postcomposes the twist with conjugation by `a`. -/
theorem ad_left (a : G) : B.ad (B.left a δ) = (B.ad δ).trans (MulAut.conj a) := by
  ext g
  apply (B.chart (B.left a δ)).injective
  change B.left (B.ad (B.left a δ) g) (B.left a δ) =
    B.left (a * B.ad δ g * a⁻¹) (B.left a δ)
  rw [← B.right_eq_left_ad, B.commute, B.right_eq_left_ad δ, ← B.mul_left,
    ← B.mul_left, inv_mul_cancel_right]

/-- Changing the origin from `δ` to `aδ` acts on chart arguments by right translation. -/
theorem chart_left (a b : G) : B.chart (B.left a δ) b = B.chart δ (b * a) :=
  (B.mul_left b a δ).symm

/-- The chart intertwines twisted conjugation and conjugation on the space. -/
theorem conj_chart (a x : G) :
    B.conj x (B.chart δ a) = B.chart δ (twistedConj (B.ad δ) x a) := by
  change B.right (B.left x⁻¹ (B.left a δ)) x = B.left (x⁻¹ * a * B.ad δ x) δ
  rw [← B.mul_left, B.commute, B.right_eq_left_ad, B.mul_left (x⁻¹ * a)]

theorem conj_chart_eq_iff (a b x : G) :
    B.conj x (B.chart δ a) = B.chart δ b ↔ x⁻¹ * a * B.ad δ x = b := by
  rw [B.conj_chart, (B.chart δ).injective.eq_iff, twistedConj_apply]

/-- The same element of `H` witnesses conjugacy in either description. -/
theorem isConjugate_chart_iff (H : Subgroup G) (a b : G) :
    B.IsConjugate H (B.chart δ a) (B.chart δ b) ↔ IsTwistedConjugate H (B.ad δ) a b := by
  simp only [IsConjugate, IsTwistedConjugate, B.conj_chart_eq_iff]

/-- The full stabilizer of `aδ` is the twisted centralizer of `a`. -/
theorem centralizer_chart (a : G) :
    B.centralizer (B.chart δ a) = twistedCentralizer (B.ad δ) a := by
  ext x
  exact B.conj_chart_eq_iff δ a a x

theorem mem_centralizer_iff_ad_eq (x : G) :
    x ∈ B.centralizer δ ↔ B.ad δ x = x := by
  have h : B.chart δ 1 = δ := B.one_left δ
  have hx := B.conj_chart_eq_iff δ 1 1 x
  rw [h, mul_one, inv_mul_eq_one] at hx
  exact hx.trans eq_comm

/-- The algebraic chart formulas for arbitrary groups and twisted spaces. -/
theorem chart_formulas : ChartStatement.{u, v} := by
  intro G X _ B δ
  exact ⟨B.right_eq_left_ad δ, B.ad_left δ, B.chart_left δ, B.conj_chart δ,
    B.isConjugate_chart_iff δ, B.centralizer_chart δ, B.mem_centralizer_iff_ad_eq δ⟩

end Langlands.Endoscopy.TwistedSpace
