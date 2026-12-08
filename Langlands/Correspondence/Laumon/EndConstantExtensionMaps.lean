import Langlands.Correspondence.Laumon.EndFieldBaseChange
import Langlands.Correspondence.Laumon.StrictTargetTrait

/-!
# The end rings and the strict target trait under an extension of the constants

For a field extension `k → k₁`, the coefficientwise base change `endFieldMap k k₁` of the end
fields restricts to the end rings (`endRingMap`), and the embedding `endClosureMap k k₁` of the
separable generic closures restricts to the maximal unramified subextensions
(`endUnramifiedMap`), to the strict rings (`endStrictRingMap`) and induces a map of the strict
residue rings (`strictResidueMap`). These maps are compatible with the constants, the
uniformizers, the inclusions of the end rings into the strict rings, the residue maps and, for
compatible Galois automorphisms, with the Galois actions on the strict trait.
-/

noncomputable section

universe u

open Polynomial

namespace Langlands.Henniart.Laumon

variable (k k₁ : Type u) [Field k] [Field k₁] [Algebra k k₁]

section EndRing

/-- Coefficientwise base change of a power series, viewed as a Laurent series. -/
theorem laurentSeriesMap_ofPowerSeries (p : PowerSeries k) :
    laurentSeriesMap k k₁ (HahnSeries.ofPowerSeries ℤ k p) =
      HahnSeries.ofPowerSeries ℤ k₁ (PowerSeries.map (algebraMap k k₁) p) := by
  ext n
  rw [laurentSeriesMap_coeff, PowerSeries.coeff_coe, PowerSeries.coeff_coe]
  split_ifs
  · exact map_zero _
  · exact (PowerSeries.coeff_map _ _ _).symm

/-- The base change of the end fields preserves power series. -/
theorem endFieldMap_mem_endRing (x : endField k) (hx : x ∈ endRing k) :
    endFieldMap k k₁ x ∈ endRing k₁ := by
  obtain ⟨p, hp⟩ := (mem_endRing_iff k x).mp hx
  exact (mem_endRing_iff k₁ _).mpr ⟨PowerSeries.map (algebraMap k k₁) p, by
    rw [endFieldMap_coe, ← hp, laurentSeriesMap_ofPowerSeries]⟩

/-- The base change `endRing k → endRing k₁` of the end rings. -/
def endRingMap : endRing k →+* endRing k₁ :=
  (endFieldMap k k₁).restrict (endRing k) (endRing k₁) (endFieldMap_mem_endRing k k₁)

theorem coe_endRingMap (x : endRing k) :
    ((endRingMap k k₁ x : endRing k₁) : endField k₁) = endFieldMap k k₁ (x : endField k) :=
  rfl

theorem endPowerSeriesHom_endRingMap (x : endRing k) :
    endPowerSeriesHom k₁ (endRingMap k k₁ x) =
      PowerSeries.map (algebraMap k k₁) (endPowerSeriesHom k x) := by
  rw [endPowerSeriesHom_eq_iff, ← laurentSeriesMap_ofPowerSeries, ofPowerSeries_endPowerSeriesHom]
  rfl

theorem endResidue_endRingMap (x : endRing k) :
    endResidue k₁ (endRingMap k k₁ x) = algebraMap k k₁ (endResidue k x) := by
  rw [endResidue_apply, endResidue_apply, endPowerSeriesHom_endRingMap,
    ← PowerSeries.coeff_zero_eq_constantCoeff_apply, ← PowerSeries.coeff_zero_eq_constantCoeff_apply,
    PowerSeries.coeff_map]

theorem endResidue_comp_endRingMap :
    (endResidue k₁).comp (endRingMap k k₁) = (algebraMap k k₁).comp (endResidue k) :=
  RingHom.ext (endResidue_endRingMap k k₁)

theorem endRingMap_endConstantHom (c : k) :
    endRingMap k k₁ (endConstantHom k c) = endConstantHom k₁ (algebraMap k k₁ c) :=
  Subtype.ext (endFieldMap_constant k k₁ c)

theorem endRingMap_comp_endConstantHom :
    (endRingMap k k₁).comp (endConstantHom k) = (endConstantHom k₁).comp (algebraMap k k₁) :=
  RingHom.ext (endRingMap_endConstantHom k k₁)

theorem endRingMap_endUniformizer (e : FourierEnd) :
    endRingMap k k₁ (endUniformizer k e) = endUniformizer k₁ e :=
  Subtype.ext (endFieldMap_endUniformizer k k₁ e)

theorem endRingMap_comp_endChartCoordinate (e : FourierEnd) :
    (endRingMap k k₁).comp (endChartCoordinate k e) =
      (endChartCoordinate k₁ e).comp (mapRingHom (algebraMap k k₁)) := by
  refine Polynomial.ringHom_ext (fun c => ?_) ?_
  · simp only [RingHom.comp_apply, endChartCoordinate, coe_eval₂RingHom, eval₂_C,
      coe_mapRingHom, map_C]
    exact endRingMap_endConstantHom k k₁ c
  · simp only [RingHom.comp_apply, endChartCoordinate, coe_eval₂RingHom, eval₂_X,
      coe_mapRingHom, map_X]
    exact endRingMap_endUniformizer k k₁ e

end EndRing

section Unramified

theorem endClosureMap_algebraMap (a : endField k) :
    endClosureMap k k₁ (algebraMap (endField k) (endGenericClosure k) a) =
      algebraMap (endField k₁) (endGenericClosure k₁) (endFieldMap k k₁ a) :=
  sepClosureMap_algebraMap _ a

/-- The embedding of separable generic closures preserves the maximal unramified
subextensions. -/
theorem endClosureMap_mem_endUnramifiedField {x : endGenericClosure k}
    (hx : x ∈ endUnramifiedField k) : endClosureMap k k₁ x ∈ endUnramifiedField k₁ := by
  let P : IntermediateField (endField k) (endGenericClosure k) :=
    { (endUnramifiedField k₁).toSubfield.comap (endClosureMap k k₁) with
      algebraMap_mem' := fun a => by
        change endClosureMap k k₁ _ ∈ endUnramifiedField k₁
        rw [endClosureMap_algebraMap]
        exact (endUnramifiedField k₁).algebraMap_mem _ }
  have hle : endUnramifiedField k ≤ P := IntermediateField.adjoin_le_iff.mpr fun c hc =>
    IntermediateField.subset_adjoin (endField k₁) (endConstants k₁ : Set (endGenericClosure k₁))
      (endClosureMap_mem_endConstants k k₁ c hc)
  exact hle hx

/-- The restriction `K^nr → K₁^nr` of the embedding of separable generic closures. -/
def endUnramifiedMap : endUnramifiedField k →+* endUnramifiedField k₁ :=
  ((endClosureMap k k₁).comp (endUnramifiedField k).toSubfield.subtype).codRestrict
    (endUnramifiedField k₁).toSubalgebra.toSubsemiring
    fun x => endClosureMap_mem_endUnramifiedField k k₁ x.2

theorem coe_endUnramifiedMap (x : endUnramifiedField k) :
    ((endUnramifiedMap k k₁ x : endUnramifiedField k₁) : endGenericClosure k₁) =
      endClosureMap k k₁ (x : endGenericClosure k) :=
  rfl

theorem endUnramifiedMap_comp_algebraMap :
    (endUnramifiedMap k k₁).comp ((endUnramifiedInclusion k).comp (endRing k).subtype) =
      ((endUnramifiedInclusion k₁).comp (endRing k₁).subtype).comp (endRingMap k k₁) :=
  RingHom.ext fun r => Subtype.ext (endClosureMap_algebraMap k k₁ (r : endField k))

theorem algebraMap_comp_endUnramifiedMap :
    (algebraMap (endUnramifiedField k₁) (endGenericClosure k₁)).comp (endUnramifiedMap k k₁) =
      (endClosureMap k k₁).comp (algebraMap (endUnramifiedField k) (endGenericClosure k)) :=
  rfl

end Unramified

section Strict

/-- The embedding of the maximal unramified subextensions preserves the strict rings, the
integral closures of the end rings. -/
theorem endUnramifiedMap_mem_endStrictRing {x : endUnramifiedField k}
    (hx : x ∈ endStrictRing k) : endUnramifiedMap k k₁ x ∈ endStrictRing k₁ := by
  let _ := endStrictAlgebra k
  let _ := endStrictAlgebra k₁
  obtain ⟨p, hp, hpx⟩ : IsIntegral (endRing k) x := hx
  change IsIntegral (endRing k₁) (endUnramifiedMap k k₁ x)
  refine ⟨p.map (endRingMap k k₁), hp.map _, ?_⟩
  have hcomp : (algebraMap (endRing k₁) (endUnramifiedField k₁)).comp (endRingMap k k₁) =
      (endUnramifiedMap k k₁).comp (algebraMap (endRing k) (endUnramifiedField k)) :=
    (endUnramifiedMap_comp_algebraMap k k₁).symm
  rw [eval₂_map, hcomp, ← hom_eval₂, hpx, map_zero]

/-- The restriction `R^nr → R₁^nr` of the embedding of separable generic closures to the strict
rings. -/
def endStrictRingMap : endStrictRing k →+* endStrictRing k₁ :=
  ((endUnramifiedMap k k₁).comp (endStrictRing k).subtype).codRestrict (endStrictRing k₁)
    fun x => endUnramifiedMap_mem_endStrictRing k k₁ x.2

theorem strictGenericHom_endStrictRingMap (x : endStrictRing k) :
    strictGenericHom k₁ (endStrictRingMap k k₁ x) = endClosureMap k k₁ (strictGenericHom k x) :=
  rfl

theorem strictGenericHom_comp_endStrictRingMap :
    (strictGenericHom k₁).comp (endStrictRingMap k k₁) =
      (endClosureMap k k₁).comp (strictGenericHom k) :=
  rfl

theorem subtype_comp_endStrictRingMap :
    (endStrictRing k₁).subtype.comp (endStrictRingMap k k₁) =
      (endUnramifiedMap k k₁).comp (endStrictRing k).subtype :=
  rfl

theorem endStrictRingMap_endStrictRingHom (r : endRing k) :
    endStrictRingMap k k₁ (endStrictRingHom k r) = endStrictRingHom k₁ (endRingMap k k₁ r) :=
  Subtype.ext (Subtype.ext (endClosureMap_algebraMap k k₁ (r : endField k)))

theorem endStrictRingMap_comp_endStrictRingHom :
    (endStrictRingMap k k₁).comp (endStrictRingHom k) =
      (endStrictRingHom k₁).comp (endRingMap k k₁) :=
  RingHom.ext (endStrictRingMap_endStrictRingHom k k₁)

theorem endStrictRingMap_strictUniformizer :
    endStrictRingMap k k₁ (strictUniformizer k) = strictUniformizer k₁ :=
  (endStrictRingMap_endStrictRingHom k k₁ (endUniformizer k .zero)).trans
    (congrArg (endStrictRingHom k₁) (endRingMap_endUniformizer k k₁ .zero))

theorem strictMaximalIdeal_le_comap_endStrictRingMap :
    strictMaximalIdeal k ≤ (strictMaximalIdeal k₁).comap (endStrictRingMap k k₁) := by
  refine Ideal.span_le.mpr ?_
  rintro _ rfl
  change endStrictRingMap k k₁ (strictUniformizer k) ∈ strictMaximalIdeal k₁
  rw [endStrictRingMap_strictUniformizer]
  exact Ideal.subset_span rfl

/-- The map `R^nr/(t) → R₁^nr/(t)` of the strict residue rings. -/
def strictResidueMap : strictResidueRing k →+* strictResidueRing k₁ :=
  Ideal.quotientMap (strictMaximalIdeal k₁) (endStrictRingMap k k₁)
    (strictMaximalIdeal_le_comap_endStrictRingMap k k₁)

theorem strictResidueMap_comp_strictResidue :
    (strictResidueMap k k₁).comp (strictResidue k) =
      (strictResidue k₁).comp (endStrictRingMap k k₁) :=
  RingHom.ext fun x => Ideal.quotientMap_mk (I := strictMaximalIdeal k₁)
    (J := strictMaximalIdeal k) (H := strictMaximalIdeal_le_comap_endStrictRingMap k k₁) (x := x)

theorem strictResidueMap_comp_strictResidueBaseHom :
    (strictResidueMap k k₁).comp (strictResidueBaseHom k) =
      (strictResidueBaseHom k₁).comp (algebraMap k k₁) :=
  RingHom.ext fun c =>
    (RingHom.congr_fun (strictResidueMap_comp_strictResidue k k₁)
      (endStrictRingHom k (endConstantHom k c))).trans
      (congrArg (strictResidue k₁)
        ((endStrictRingMap_endStrictRingHom k k₁ _).trans
          (congrArg (endStrictRingHom k₁) (endRingMap_endConstantHom k k₁ c))))

end Strict

section Galois

variable {k k₁} (σ : Gal(endGenericClosure k/endField k))
  (σ' : Gal(endGenericClosure k₁/endField k₁))
  (h : ∀ x, endClosureMap k k₁ (σ x) = σ' (endClosureMap k k₁ x))

include h

theorem endUnramifiedMap_comp_unramifiedGalois :
    (endUnramifiedMap k k₁).comp (unramifiedGalois σ) =
      (unramifiedGalois σ').comp (endUnramifiedMap k k₁) :=
  RingHom.ext fun x => Subtype.ext (h (x : endGenericClosure k))

theorem endStrictRingMap_comp_strictRingGalois :
    (endStrictRingMap k k₁).comp (strictRingGalois σ) =
      (strictRingGalois σ').comp (endStrictRingMap k k₁) :=
  RingHom.ext fun x => Subtype.ext (Subtype.ext (h ((x : endUnramifiedField k) :
    endGenericClosure k)))

theorem strictResidueMap_comp_strictResidueGalois :
    (strictResidueMap k k₁).comp (strictResidueGalois σ) =
      (strictResidueGalois σ').comp (strictResidueMap k k₁) := by
  refine Ideal.Quotient.ringHom_ext (RingHom.ext fun x => ?_)
  have h₁ := RingHom.congr_fun (strictResidueGalois_comp σ) x
  have h₂ := RingHom.congr_fun (strictResidueGalois_comp σ') (endStrictRingMap k k₁ x)
  have h₃ := RingHom.congr_fun (strictResidueMap_comp_strictResidue k k₁) x
  have h₄ := RingHom.congr_fun (strictResidueMap_comp_strictResidue k k₁) (strictRingGalois σ x)
  have h₅ := RingHom.congr_fun (endStrictRingMap_comp_strictRingGalois σ σ' h) x
  simp only [RingHom.comp_apply] at h₁ h₂ h₃ h₄ h₅
  exact (congrArg (strictResidueMap k k₁) h₁).trans (h₄.trans ((congrArg _ h₅).trans
    (h₂.symm.trans (congrArg _ h₃.symm))))

end Galois

end Langlands.Henniart.Laumon
