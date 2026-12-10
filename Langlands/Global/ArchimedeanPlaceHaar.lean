import Langlands.Global.AdeleHaarProduct
import Langlands.Global.ArchimedeanComplexification
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex

/-! # Lebesgue coordinates for additive Haar measure at the infinite places -/

noncomputable section

open NumberField MeasureTheory
open scoped Classical

set_option autoImplicit false

namespace Langlands.Global

variable (K : Type*) [Field K]

/-- The scalar field in mixed coordinates at a real or complex infinite place. -/
def archimedeanPlaceScalar : ArchimedeanPlaceIndex K → Type
  | .inl _ => ℝ
  | .inr _ => ℂ

instance (v : ArchimedeanPlaceIndex K) : MeasureSpace (archimedeanPlaceScalar K v) :=
  match v with
  | .inl _ => inferInstanceAs (MeasureSpace ℝ)
  | .inr _ => inferInstanceAs (MeasureSpace ℂ)

instance (v : ArchimedeanPlaceIndex K) :
    SigmaFinite (volume : Measure (archimedeanPlaceScalar K v)) := by
  cases v
  · exact inferInstanceAs (SigmaFinite (volume : Measure ℝ))
  · exact inferInstanceAs (SigmaFinite (volume : Measure ℂ))

variable [NumberField K] [MeasurableSpace (InfiniteAdeles K)] [BorelSpace (InfiniteAdeles K)]

/-- Additive Haar measure on the infinite adeles, normalized by product Lebesgue measure. -/
def infiniteAdeleLebesgue : Measure (InfiniteAdeles K) :=
  (volume : Measure (mixedEmbedding.mixedSpace K)).map (infiniteAdeleHomeomorph K).symm

instance : (infiniteAdeleLebesgue K).IsAddHaarMeasure :=
  (InfiniteAdeleRing.ringEquiv_mixedSpace K).symm.toAddEquiv.isAddHaarMeasure_map volume
    (continuous_infiniteAdeleCoordinates_symm K) (continuous_infiniteAdeleCoordinates K)

/-- Mixed coordinates written as one dependent product indexed by all infinite places. -/
def infiniteAdelePlaceCoordinates :
    InfiniteAdeles K ≃ᵐ (∀ v, archimedeanPlaceScalar K v) :=
  (infiniteAdeleHomeomorph K).toMeasurableEquiv.trans
    (MeasurableEquiv.sumPiEquivProdPi (archimedeanPlaceScalar K)).symm

@[simp] theorem infiniteAdelePlaceCoordinates_symm_real
    (x : ∀ v, archimedeanPlaceScalar K v) (v : {v : InfinitePlace K // v.IsReal}) :
    (infiniteAdelePlaceCoordinates K).symm x v.val =
      (InfinitePlace.Completion.ringEquivRealOfIsReal v.property).symm (x (.inl v)) :=
  infiniteAdeleCoordinates_symm_real K _ v.val v.property

@[simp] theorem infiniteAdelePlaceCoordinates_symm_complex
    (x : ∀ v, archimedeanPlaceScalar K v) (v : {v : InfinitePlace K // v.IsComplex}) :
    (infiniteAdelePlaceCoordinates K).symm x v.val =
      (InfinitePlace.Completion.ringEquivComplexOfIsComplex v.property).symm (x (.inr v)) :=
  infiniteAdeleCoordinates_symm_complex K _ v.val v.property

/-- In the single dependent product, infinite-adelic Lebesgue measure is the product
of real Lebesgue measure and planar complex Lebesgue measure at the individual places. -/
theorem measurePreserving_infiniteAdelePlaceCoordinates :
    MeasurePreserving (infiniteAdelePlaceCoordinates K) (infiniteAdeleLebesgue K)
      (Measure.pi fun v => (volume : Measure (archimedeanPlaceScalar K v))) := by
  let e := (infiniteAdeleHomeomorph K).toMeasurableEquiv
  have he : MeasurePreserving e (infiniteAdeleLebesgue K) volume :=
    ⟨e.measurable, e.map_map_symm⟩
  exact (volume_measurePreserving_sumPiEquivProdPi_symm (archimedeanPlaceScalar K)).comp he

/-- A product of infinite-adelic measures indexed by a singleton can be evaluated
directly in the dependent real and complex coordinates. -/
theorem measurePreserving_infiniteAdelePlaceCoordinates_funUnique
    (I : Type*) [Unique I] :
    MeasurePreserving
      ((MeasurableEquiv.funUnique I (InfiniteAdeles K)).trans
        (infiniteAdelePlaceCoordinates K))
      (Measure.pi fun _ : I => infiniteAdeleLebesgue K)
      (Measure.pi fun v => (volume : Measure (archimedeanPlaceScalar K v))) :=
  (measurePreserving_infiniteAdelePlaceCoordinates K).comp
    (measurePreserving_funUnique (infiniteAdeleLebesgue K) I)

end Langlands.Global
