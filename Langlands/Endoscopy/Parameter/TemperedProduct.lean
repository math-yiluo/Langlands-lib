import Langlands.Endoscopy.Parameter.PairProduct

/-! # The gamma product when the Arthur factor acts trivially -/

noncomputable section
namespace Langlands.Endoscopy.Parameter
open Filter _root_.Topology LocalKind Langlands.LocalFactor CommonClosure CommonClosureWeilDeligne
open Langlands.Endoscopy.LocalFactor

universe u v
variable {p : ℕ} [Fact p.Prime] {F : PadicField.{u} p} {E : Extension F} {m n t : ℕ}

theorem diagonalA_eq_swap {W : Type u} [Group W] [TopologicalSpace W]
    (A : ARep nonarchimedean W n) (h : TemperedA A) : diagonalA A = swapRep A := by
  apply Subtype.ext
  apply MonoidHom.ext
  rintro ⟨⟨w,d⟩,a⟩
  have he (b : SL₂) : A.val ((w,a),b) = A.val ((w,a),1) := by
    calc
      _ = A.val (((w,a),1) * (1,b)) := by simp
      _ = _ := by rw [map_mul, h b, mul_one]
  exact (he a).trans (he d).symm

theorem normalizedGamma_eventually_ne_zero (φ : LRep nonarchimedean (weilSubgroup F E) n)
    (ψ : AdditiveCharacter F E) (μ : HaarMeasure F E) (z : ℂ) :
    ∀ᶠ w in 𝓝[≠] z, normalizedGamma.{u,v} F E φ ψ μ w ≠ 0 := by
  let A := artinFactorPair.{u,v} F E φ
  let Φ := parameterFrobenius F E
  have hl (a : ℂ) : ∀ᶠ w in 𝓝[≠] z, pairL F E A Φ (a + w) ≠ 0 := by
    apply (meromorphicOrderAt_ne_top_iff_eventually_ne_zero
      (show MeromorphicAt (fun w => pairL F E A Φ (a + w)) z from
        shifted_meromorphic _ _ (card_gt_one F E) a z)).mp
    exact shifted_finiteOrder _ _ (card_gt_one F E) a z
  filter_upwards [hl 1, hl 0] with w h₁ h₀
  rw [zero_add] at h₀
  simp only [normalizedGamma, parameterGamma, modifiedGamma, arthurGamma]
  exact div_ne_zero (mul_ne_zero (Units.ne_zero _) h₁) h₀

namespace QuadraticWeilLift
variable (s : QuadraticWeilLift F E)
  (A : ARep nonarchimedean (weilSubgroup F E) m)
  (B : ARep nonarchimedean (weilSubgroup F E) n)
  (ψ : AdditiveCharacter F E) (μ : HaarMeasure F E)

theorem pairRatio_tempered (hA : TemperedA A) (hB : TemperedA B) (z : ℂ) :
    s.pairRatio.{u,v} A B ψ μ =ᶠ[𝓝[≠] z] fun _ => 1 := by
  unfold pairRatio pairNumerator pairDenominator
  rw [diagonalA_eq_swap A hA, diagonalA_eq_swap B hB]
  filter_upwards [normalizedGamma_eventually_ne_zero.{u,v} (s.pairDenominator A B) ψ μ z]
    with w hw using div_self hw

theorem pairExponent_tempered (hA : TemperedA A) (hB : TemperedA B) :
    s.pairExponent.{u,v} A B = 0 := by
  unfold pairExponent pairNumerator pairDenominator
  rw [diagonalA_eq_swap A hA, diagonalA_eq_swap B hB, sub_self]

variable {d : Fin t → ℕ} (X : ∀ i, ARep nonarchimedean (weilSubgroup F E) (d i))

/-- The punctured germ at zero, where individual gamma representatives may vanish. -/
def pairGerm : Germ (𝓝[≠] (0 : ℂ)) ℂ := (s.pairProduct.{u,v} X ψ μ : ℂ → ℂ)

theorem pairProduct_eventually_ne_zero (z : ℂ) :
    ∀ᶠ w in 𝓝[≠] z, s.pairProduct.{u,v} X ψ μ w ≠ 0 := by
  have hall : ∀ᶠ w in 𝓝[≠] z, ∀ i j, s.pairRatio.{u,v} (X i) (X j) ψ μ w ≠ 0 := by
    refine eventually_all.mpr fun i => eventually_all.mpr fun j => ?_
    filter_upwards [normalizedGamma_eventually_ne_zero.{u,v} (s.pairNumerator (X i) (X j)) ψ μ z,
      normalizedGamma_eventually_ne_zero.{u,v} (s.pairDenominator (X i) (X j)) ψ μ z]
      with w hn hd using div_ne_zero hn hd
  filter_upwards [hall] with w hw
  exact Finset.prod_ne_zero_iff.mpr fun i _ => Finset.prod_ne_zero_iff.mpr fun j _ => hw i j

theorem pairGerm_isUnit : IsUnit (s.pairGerm.{u,v} ψ μ X) := by
  refine isUnit_iff_exists_inv.mpr ⟨((fun z => (s.pairProduct.{u,v} X ψ μ z)⁻¹) :
    Germ (𝓝[≠] (0 : ℂ)) ℂ), ?_⟩
  unfold pairGerm
  rw [← Germ.coe_mul, ← Germ.coe_one]
  apply Germ.coe_eq.mpr
  filter_upwards [s.pairProduct_eventually_ne_zero.{u,v} ψ μ X 0] with w hw using mul_inv_cancel₀ hw

theorem pairProduct_tempered (h : ∀ i, TemperedA (X i)) (z : ℂ) :
    s.pairProduct.{u,v} X ψ μ =ᶠ[𝓝[≠] z] fun _ => 1 := by
  have hall : ∀ᶠ w in 𝓝[≠] z, ∀ i j, s.pairRatio.{u,v} (X i) (X j) ψ μ w = 1 :=
    eventually_all.mpr fun i => eventually_all.mpr fun j =>
      s.pairRatio_tempered (X i) (X j) ψ μ (h i) (h j) z
  filter_upwards [hall] with w hw
  simp [pairProduct, hw]

theorem pairGerm_tempered (h : ∀ i, TemperedA (X i)) : s.pairGerm.{u,v} ψ μ X = 1 :=
  Germ.coe_eq.mpr (s.pairProduct_tempered ψ μ X h 0)

theorem pairProduct_extends_tempered (h : ∀ i, TemperedA (X i)) :
    ExtendsAtZero (s.pairProduct.{u,v} X ψ μ) 1 :=
  ⟨fun _ => 1, analyticAt_const, rfl, s.pairProduct_tempered ψ μ X h 0⟩

theorem pairSum_tempered (h : ∀ i, TemperedA (X i)) : s.pairSum.{u,v} X = 0 := by
  unfold pairSum
  exact Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ =>
    s.pairExponent_tempered _ _ (h i) (h j)

end QuadraticWeilLift
end Langlands.Endoscopy.Parameter
