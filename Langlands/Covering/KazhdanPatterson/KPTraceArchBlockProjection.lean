import Langlands.Covering.KazhdanPatterson.KPArchCoverPowers
import Langlands.Covering.KazhdanPatterson.KPFixedCentreSecondBlock

/-! # Projection of the archimedean trace block to infinite matrices -/
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 1200000
open scoped Classical RestrictedProduct
namespace Langlands.KazhdanPatterson
open KTheory NumberField Filter Global RealReductive _root_.Topology
open NormalizedTwoCocycle.Extension (projection inl)
open _root_.MeasureTheory _root_.MeasureTheory.Measure
attribute [local instance] trivialCoefficientAction
variable {K : Type} [Field K] [NumberField K] {n r : ℕ} [NeZero n]
  {A : Type} [CommGroup A]
  (D : RestrictedProductCocycleData (adelicTameLinearLevel (kpNumberFieldIntegralRings (K := K))
    (kpNumberFieldTamePlaces (K := K) n) r) A)
local notation "I" => NumberField.InfinitePlace K
local notation "S" => kpArchimedeanPlaces K
local notation "L" => fun i => (D.localCocycle i).Extension
local notation "B" => ∀ i : ↥(kpArchimedeanPlaces K), (L) i.val
local notation "G" => kpPureArchimedeanSubgroup D
local notation "M" => InfiniteAdelicGL K r

/-- Evaluate the product indexed by the archimedean subset at its infinite places. -/
def kpArchBlockFamily : (B) →* (∀ v : I, (L) (.inr v)) where
  toFun y v := y ⟨.inr v, inr_mem_kpArchimedeanPlaces v⟩
  map_one' := rfl
  map_mul' _ _ := rfl

/-- The infinite linear component of the archimedean block. -/
def kpArchBlockProjection : (B) →* M :=
  (kpPureArchimedeanProjection D).comp ((kpArchAssembly D).comp (kpArchBlockFamily D))

section
variable [Finite ↥(kpArchimedeanPlaces K)]

theorem kpSecondBlock_eq_archAssembly (y : B) :
    D.kpSecondBlock S y = (kpArchAssembly D (kpArchBlockFamily D y)).val := by
  rw [D.kpSecondBlock_eq]
  apply congrArg D.coverMap
  apply RestrictedProduct.ext
  rintro (w|v)
  · exact RestrictedProductCocycleData.restrictIn_apply_of_notMem _ (inl_notMem_kpArchimedeanPlaces w)
  · rw [RestrictedProductCocycleData.restrictIn_apply_of_mem _ (inr_mem_kpArchimedeanPlaces v)]
    exact kpBlockMap.second D.liftedLevel (fun p => p.elim) _ ⟨.inr v, inr_mem_kpArchimedeanPlaces v⟩

theorem projection_kpSecondBlock (y : B) :
    kpNumberFieldAdelicProjection D (D.kpSecondBlock S y) =
      AdelicGL.ofInfinite K r (kpArchBlockProjection D y) := by
  rw [kpSecondBlock_eq_archAssembly]
  exact (ofInfinite_kpPureArchimedeanProjection D _).symm

/-- The discrepancy from any splitting is an adelic coefficient. -/
theorem kpSecondBlock_eq_coefficient (j : M →* D.cocycle.Extension)
    (hj : ∀ a, kpNumberFieldAdelicProjection D (j a) = AdelicGL.ofInfinite K r a) (y : B) :
    ∃ z : A, D.kpSecondBlock S y = inl D.cocycle z * j (kpArchBlockProjection D y) := by
  have he := (kpNumberFieldAdelicProjection_eq_one_iff D
    (D.kpSecondBlock S y * (j (kpArchBlockProjection D y))⁻¹)).mp
      (by rw [map_mul, map_inv, projection_kpSecondBlock, hj, mul_inv_cancel])
  exact ⟨_,mul_inv_eq_iff_eq_mul.mp he⟩
end

/-- The pushforward of a block Haar measure is a Haar measure on the
infinite linear group, without a further scaling choice. -/
def KPArchBlockProjectionStatement : Prop :=
  ∀ [Finite A] [∀ i, TopologicalSpace (D.localCocycle i).Extension]
    [∀ i, IsTopologicalGroup (D.localCocycle i).Extension],
    (∀ᶠ i in cofinite, IsOpen (D.liftedLevel i : Set (L i))) →
    (∀ i, IsLocalHomeomorph (projection (D.localCocycle i))) →
    Function.Surjective (kpArchBlockProjection D) ∧ IsProperMap (kpArchBlockProjection D) ∧
    ∀ [MeasurableSpace (B)] [BorelSpace (B)] [MeasurableSpace M] [BorelSpace M]
      (α : Measure (B)) [α.IsHaarMeasure], (α.map (kpArchBlockProjection D)).IsHaarMeasure

theorem kpArchBlockProjection_spec : KPArchBlockProjectionStatement D := by
  intro _ _ _ ho hp
  let := D.adelicTopology
  let := D.adelic_isTopologicalGroup ho
  let e : I ≃ ↥(kpArchimedeanPlaces K) := Equiv.ofInjective _ Sum.inr_injective
  let h := (Homeomorph.piCongrLeft (Y := fun i : ↥(kpArchimedeanPlaces K) => L i.val) e).symm
  have hq := isFiniteCentralCover_kpPureArchimedeanProjection D ho hp
  have hs : Function.Surjective (kpArchBlockProjection D) :=
    hq.surjective.comp ((kpArchAssembly_surjective D).comp h.surjective)
  have ht : IsProperMap (kpArchBlockProjection D) :=
    hq.isProperMap.comp ((isProperMap_kpArchAssembly D ho hp).comp h.isProperMap)
  refine ⟨hs,ht,?_⟩
  intro _ _ _ _ α _
  exact isHaarMeasure_map α (kpArchBlockProjection D) ht.continuous hs
    (hasBasis_cocompact.tendsto_right_iff.mpr fun _ hk =>
      (ht.isCompact_preimage hk).compl_mem_cocompact)

end Langlands.KazhdanPatterson
