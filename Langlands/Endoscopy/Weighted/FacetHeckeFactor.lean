import Langlands.Endoscopy.Weighted.FacetHeckeBorel
import Langlands.Endoscopy.Weighted.FacetHeckeLiftHeight
import Langlands.Endoscopy.Weighted.FacetHeckeWalls
import Langlands.Endoscopy.Weighted.FacetWallSeparation
import Langlands.Endoscopy.Weighted.FacetIwahoriFactors

/-! # From residual index witnesses to a factorization by incident alcove fixers -/

noncomputable section
namespace Langlands.Endoscopy.Weighted.Facet

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Nonstandard MulAction
open scoped CategoryTheory.MonObj RationalLie GroupScheme.Lie.FieldLie

universe i x y r u w
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
set_option maxRecDepth 16000
set_option synthInstance.maxHeartbeats 150000

variable {D : BasedDatum.{i,x,y}} {I S R : Set D.I} {k : Type r} [Field k] [Finite k]
  {t : Transport R k} {v₀ v v' p p₁ p₂ c₀ : ToralPoint D ℚ} {Z : Residual t v}
  {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {A : FieldFrame k F} {B : TameFrame A} {P : TameGrading B} {C : Chart R P}
  {V : Type w} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {e : V ≃ₗ[ℝ] RealCocharacters D} {W : Words I} {Y : Inherited t S W v₀ e P}

/-- Changing alcoves by a lift conjugates the full pointwise fixers. -/
theorem Chart.Lifts.conj_mem_alcoveFixer_iff {n : t.iwahoriWeyl v₀} {g : rationalPoints C.G}
    (hn : C.Lifts t n g) (ht : C.Realizes t) (f : C.Coordinates) (hc : t.Position c₀)
    (hp : t.Position p) (h : t.SameAlcove (n.val c₀) p) (x : rationalPoints C.G) :
    g * x * g⁻¹ ∈ C.alcoveFixer t p ↔ x ∈ C.alcoveFixer t c₀ := by
  have hiff (y) (hy : t.Position y) :
      t.SameAlcove p (n.val y) ↔ t.SameAlcove c₀ y := by
    rw [← hn.sameAlcove_iff ht f hc hy]
    have hc' := Transport.position_iwahoriWeyl n hc
    have hy' := Transport.position_iwahoriWeyl n hy
    exact ⟨fun h' => h.trans h' hc' hp hy', fun h' => h.symm.trans h' hp hc' hy'⟩
  constructor
  · intro hx
    refine Subgroup.mem_iInf.mpr fun y => Subgroup.mem_iInf.mpr fun ⟨hy, hcy⟩ => ?_
    have hy' : C.Fixes (n.val y) (g * x * g⁻¹) :=
      Subgroup.mem_iInf.mp (Subgroup.mem_iInf.mp hx _) ⟨Transport.position_iwahoriWeyl n hy,
        (hiff y hy).mpr hcy⟩
    have hcomp := ((hn y hy).trans (Chart.carries_self_iff.mpr hy')).trans (hn y hy).symm
    rw [inv_mul_cancel_right, inv_mul_cancel_left] at hcomp
    exact Chart.carries_self_iff.mp hcomp
  · intro hx
    refine Subgroup.mem_iInf.mpr fun y => Subgroup.mem_iInf.mpr fun ⟨hy, hpy⟩ => ?_
    obtain ⟨z, rfl⟩ := n.val.surjective y
    have hz := Transport.position_iwahoriWeyl n⁻¹ hy
    change t.Position (n.val.symm (n.val z)) at hz
    rw [Equiv.symm_apply_apply] at hz
    have hz' : C.Fixes z x := Subgroup.mem_iInf.mp (Subgroup.mem_iInf.mp hx _)
      ⟨hz, (hiff z hz).mp hpy⟩
    rw [mul_assoc]
    exact Chart.carries_self_iff.mp
      (((hn z hz).symm.trans (Chart.carries_self_iff.mpr hz')).trans (hn z hz))

namespace Inherited.At

/-- Lift any residual witnesses in the index data. The two discrepancies lie
on the right of the prescribed lifts, in the two respective alcove fixers. -/
theorem factor_of_residual (U : Y.At Z) (he : t.Invariant e) (h₀ : t.Position v₀)
    (hv : t.Position v) {n n' : t.iwahoriWeyl v₀} {g g' m : rationalPoints Y.C.G}
    {τ : ∀ d, t.grade v d ≃+ t.grade v' d}
    (hm : Y.f.GradedTranslation v v' m τ)
    (ha : valuationHeight Y.C.G m = Y.C.eval t e (t.flatHeight e R (n.val v - v)))
    (hg : Y.C.Lifts t n g) (hg' : Y.C.Lifts t n' g')
    (hr : ∀ a : R, n.val v (D.datum.root a) = v' (D.datum.root a)) (hn' : n'.val v = v)
    (h₁ : ∀ k : U.compact.K, U.compact.red k ∈ t.borel Z p₁ → k.val ∈ Y.C.alcoveFixer t p₁)
    (h₂ : ∀ k : U.compact.K, U.compact.red k ∈ t.borel Z p₂ → k.val ∈ Y.C.alcoveFixer t p₂)
    (σ : ∀ d, t.grade v d → t.grade v' d) (z₂ z' z₁ : Z.H)
    (hs : t.Sends n σ) (hz₂ : z₂ ∈ t.borel Z p₂) (hz₁ : z₁ ∈ t.borel Z p₁)
    (hs' : t.Sends (v := v) (v' := v) n' (fun _ z => z' • z))
    (ht : ∀ d (z : t.grade v d), τ d z = σ d ((z₂ * z' * z₁) • z)) :
    ∃ i₂ ∈ Y.C.alcoveFixer t p₂, ∃ i₁ ∈ Y.C.alcoveFixer t p₁,
      m = g * (i₂ * (g' * i₁)) := by
  obtain ⟨k₂, rfl⟩ := U.compact.onto z₂
  obtain ⟨k', rfl⟩ := U.compact.onto z'
  obtain ⟨k₁, rfl⟩ := U.compact.onto z₁
  let k := k₂ * k' * k₁
  have heq (d : ℚ) (z : t.grade v d) : τ d (U.gradeMap k⁻¹ d z) = σ d z := by
    rw [ht, U.gradeMap_apply, map_inv]
    simp only [k, map_mul, smul_inv_smul]
  have hsend : t.Sends (v := v) (v' := v') n
      (fun d z => ((U.gradeMap k⁻¹ d).trans (τ d)) z) := by
    intro y hy d s z
    simp only [AddEquiv.trans_apply, heq]
    exact hs y hy d s z
  have hval : valuationHeight Y.C.G g = valuationHeight Y.C.G (m * (k⁻¹).val) := by
    rw [U.valuationHeight_mul_val, ha]
    exact hg.valuationHeight_eq_flatHeight Y.realizes he h₀ hv
  obtain ⟨a, hpa, hma⟩ := U.factor_of_sends h₂ hv (hm.mul (U.gradedTranslation k⁻¹)) hg hr hval hsend
  have hfix := hg' v hv
  rw [hn'] at hfix
  have hval' : valuationHeight Y.C.G g' = valuationHeight Y.C.G k'.val :=
    (Chart.carries_self_iff.mp hfix).1.trans (U.valuationHeight_eq_zero k').symm
  obtain ⟨b, hpb, hmb⟩ := U.factor_of_sends h₁ hv (U.gradedTranslation k') hg'
    (fun _ => by rw [hn']) hval' hs'
  refine ⟨a * k₂.val, (Y.C.alcoveFixer t p₂).mul_mem hpa (h₂ k₂ hz₂),
    b * k₁.val, (Y.C.alcoveFixer t p₁).mul_mem hpb (h₁ k₁ hz₁), ?_⟩
  have hm' : m = g * a * k.val := by
    rw [← hma, Subgroup.coe_inv, inv_mul_cancel_right]
  rw [hm']
  simp only [k, Subgroup.coe_mul, hmb, mul_assoc]

end Inherited.At
end Langlands.Endoscopy.Weighted.Facet
