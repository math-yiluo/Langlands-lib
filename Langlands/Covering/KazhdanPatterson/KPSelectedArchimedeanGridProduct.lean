import Langlands.Covering.KazhdanPatterson.KPArchimedeanPartialIntegralConvergence
import Langlands.Covering.KazhdanPatterson.KPSelectedGridIntegral
import Langlands.Covering.KazhdanPatterson.KPSimpleRootArchimedeanProfiles
import Langlands.Covering.KazhdanPatterson.KPStarArchimedeanGridSection
import Langlands.Global.AdelicGindikinKarpelevich

/-! # The selected archimedean grid in local inversion coordinates -/

noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2300000

namespace Langlands.KazhdanPatterson

open NumberField Set _root_.MeasureTheory Langlands.Analysis
open Langlands.Covering.GenuineAutomorphic Langlands.GeneralLinear Langlands.Global
open Langlands.Global.AdelicGindikinKarpelevich (inversionEquiv inversionUnipotentElement map_inversionUnipotentElement)
open Langlands.Global.PrimitiveAdelicHeight
open scoped Classical RestrictedProduct

attribute [local instance] trivialCoefficientAction

universe u v

variable {K : Type u} [Field K] [NumberField K] {m : ℕ}

set_option quotPrecheck false

local notation "r" => (m + 1)
local notation "W" => Equiv.Perm (Fin r)
local notation "I" => ArchimedeanPlaceIndex K
local notation "VR" => {v : NumberField.InfinitePlace K // v.IsReal}
local notation "VC" => {v : NumberField.InfinitePlace K // v.IsComplex}
local notation "Scal" => archimedeanPlaceScalar K
local notation "P" q:max => (kpArchimedeanPlaceModel q)
local notation "J(" w ")" => ↥(permutationInversions r w⁻¹)
local notation "XG(" w ")" => ((VR → J(w) → ℝ) × (VC → J(w) → ℂ))
local notation "XA(" w ")" => KPPartialArchimedeanInversionCoordinates (Finset.univ : Finset I) (fun _ => w)
local notation "MA(" w ")" => kpPartialArchimedeanInversionMeasure (Finset.univ : Finset I) (fun _ => w)

set_option quotPrecheck true

private def archimedeanUnivEquiv : ↥(Finset.univ : Finset I) ≃ I where
  toFun := Subtype.val
  invFun q := ⟨q, Finset.mem_univ _⟩
  left_inv _ := Subtype.ext rfl
  right_inv _ := rfl

/-- Split or assemble the archimedean grid and reindex each block by the local inversion roots. -/
def kpSelectedArchimedeanGridProductCoordinates (w : W) : XG(w) ≃ᵐ XA(w) :=
  (MeasurableEquiv.sumPiEquivProdPi (fun q : I => J(w) → Scal q)).symm.trans
    ((MeasurableEquiv.piCongrRight (fun q : I =>
      MeasurableEquiv.piCongrLeft (fun _ : InversionRoot w => Scal q) (inversionEquiv w).symm)).trans
      (MeasurableEquiv.piCongrLeft (fun q : (Finset.univ : Finset I) => InversionRoot w → Scal q.val)
        (archimedeanUnivEquiv (K := K)).symm))

theorem measurePreserving_kpSelectedArchimedeanGridProductCoordinates (w : W) :
    MeasurePreserving (kpSelectedArchimedeanGridProductCoordinates (K := K) w)
      (kpSelectedArchimedeanGridMeasure (K := K) w) MA(w) := by
  let μ (q : I) := kpArchimedeanScalarMeasure q
  let μ₀ (q : I) := Measure.pi fun _ : J(w) => μ q
  let μ₁ (q : I) := Measure.pi fun _ : InversionRoot w => μ q
  let (q : I) : SigmaFinite (μ₀ q) := Measure.pi.sigmaFinite _
  let (q : I) : SigmaFinite (μ₁ q) := Measure.pi.sigmaFinite _
  have he := measurePreserving_sumPiEquivProdPi_symm μ₀
  have hr := measurePreserving_pi μ₀ μ₁ fun q =>
    measurePreserving_piCongrLeft (fun _ : InversionRoot w => μ q) (inversionEquiv w).symm
  have hu := measurePreserving_piCongrLeft
    (fun q : (Finset.univ : Finset I) => μ₁ q.val) (archimedeanUnivEquiv (K := K)).symm
  exact (hu.comp hr).comp he

private theorem gridProductCoordinates_apply (w : W) (x : XG(w)) (q : I) (i : InversionRoot w) :
    kpSelectedArchimedeanGridProductCoordinates w x ⟨q, Finset.mem_univ _⟩ i =
      (P q).ringEquiv (kpSelectedArchimedeanCoordinates w x (inversionEquiv w i) (P q).place) := by
  let e := archimedeanUnivEquiv (K := K)
  let y := (MeasurableEquiv.sumPiEquivProdPi (fun v : I => J(w) → Scal v)).symm x
  let f : ∀ v : I, InversionRoot w → Scal v :=
    MeasurableEquiv.piCongrRight (fun v : I =>
      MeasurableEquiv.piCongrLeft (fun _ : InversionRoot w => Scal v) (inversionEquiv w).symm) y
  have hq (f : ∀ v : I, InversionRoot w → Scal v) :
      MeasurableEquiv.piCongrLeft (fun v : (Finset.univ : Finset I) => InversionRoot w → Scal v.val)
        e.symm f ⟨q, Finset.mem_univ _⟩ = f q :=
    MeasurableEquiv.piCongrLeft_apply_apply
      (β := fun v : (Finset.univ : Finset I) => InversionRoot w → Scal v.val) e.symm f q
  refine (congrFun (hq f) i).trans ?_
  change MeasurableEquiv.piCongrLeft (fun _ : InversionRoot w => Scal q) (inversionEquiv w).symm
    (y q) i = _
  have hi := MeasurableEquiv.piCongrLeft_apply_apply (β := fun _ : InversionRoot w => Scal q)
    (inversionEquiv w).symm (y q) (inversionEquiv w i)
  rw [(inversionEquiv w).symm_apply_apply i] at hi
  rw [hi]
  cases q with
  | inl v =>
    change x.1 v (inversionEquiv w i) = (NumberField.InfinitePlace.Completion.ringEquivRealOfIsReal v.property)
      (kpSelectedArchimedeanCoordinates w x (inversionEquiv w i) v.val)
    unfold kpSelectedArchimedeanCoordinates
    rw [infiniteAdeleCoordinates_symm_real K _ _ v.property, RingEquiv.apply_symm_apply]
  | inr v =>
    change x.2 v (inversionEquiv w i) = (NumberField.InfinitePlace.Completion.ringEquivComplexOfIsComplex v.property)
      (kpSelectedArchimedeanCoordinates w x (inversionEquiv w i) v.val)
    unfold kpSelectedArchimedeanCoordinates
    rw [infiniteAdeleCoordinates_symm_complex K _ _ v.property, RingEquiv.apply_symm_apply]

variable {n : ℕ} [NeZero n] {A : Type v} [CommGroup A]
  (D : RestrictedProductCocycleData (adelicTameLinearLevel (kpNumberFieldIntegralRings (K := K))
    (kpNumberFieldTamePlaces (K := K) n) (m + 1)) A) (hA : ∀ a : A, a ^ n = 1)

set_option quotPrecheck false

local notation "E" => D.cocycle.Extension
local notation "p" => kpNumberFieldAdelicProjection D
local notation "V" q:max => (P q).coveredFactor p
local notation "Q" q:max => (P q).coveredFactorProjection p
local notation "Places" => KTheory.NumberFieldPlace K
local notation "S∞" => kpArchimedeanPlaces K
local notation "place" q:max => (Sum.inr (P q).place : Places)

set_option quotPrecheck true

/-- The selected inverse Weyl lift restricted to a single archimedean place. -/
def kpSelectedGridWeylLift (w : W) (a : D.RestrictedLocalCovers)
    (ha : p (D.coverMap a) = permutation r (Adeles K) w⁻¹) (q : I) : V q :=
  ⟨kpInfinitePlaceWeylLift D a (P q).place,
    ⟨permutation r (Scal q) w⁻¹, (projection_kpInfinitePlaceWeylLift D (P q) a w ha).symm⟩⟩

theorem projection_kpSelectedGridWeylLift (w : W) (a : D.RestrictedLocalCovers)
    (ha : p (D.coverMap a) = permutation r (Adeles K) w⁻¹) (q : I) :
    (Q q) (kpSelectedGridWeylLift D w a ha q) = (permutation r (Scal q) w)⁻¹ := by
  change (P q).component (p (kpInfinitePlaceWeylLift D a (P q).place)) = _
  rw [projection_kpInfinitePlaceWeylLift D (P q) a w ha,
    ArchimedeanPlaceModel.component_inclusion, map_inv]

private theorem coverMap_kpUnipotentLocalFamily_place (q : I) (u : upperUnipotent r (Scal q)) :
    D.coverMap (kpUnipotentLocalFamily D hA ((P q).upperUnipotentInclusion u)) =
      (kpArchimedeanUpperSplitting D hA q u : E) := by
  let φ := D.coverMap.comp ((kpUnipotentLocalFamilyHom D hA).comp (P q).upperUnipotentInclusion)
  let L := (V q).subtype.comp (kpArchimedeanUpperSplitting D hA q)
  have hφ (x : upperUnipotent r (Scal q)) : p (φ x) = p (L x) := by
    change p (D.coverMap (kpUnipotentLocalFamily D hA ((P q).upperUnipotentInclusion x))) =
      p ((kpArchimedeanUpperSplitting D hA q x : V q) : E)
    rw [projection_coverMap_kpUnipotentLocalFamily,
      ← (P q).inclusion_coveredFactorProjection p, projection_kpArchimedeanUpperSplitting]
    rfl
  have he := hom_eq_of_pow_surjective (kpNumberFieldAdelicProjection_ker_le_center D)
    (kpNumberFieldAdelicProjection_ker_pow D hA)
    (upperUnipotentPowerEquiv n (Nat.cast_ne_zero.mpr (NeZero.ne n) : (n : Scal q) ≠ 0)).surjective
    φ L hφ
  exact DFunLike.congr_fun he u

private theorem restriction_kpIntertwiningUnipotentFamily_grid (w : W) (x : XG(w)) (q : I) :
    let Y (i : J(w)) : Adeles K := (kpSelectedArchimedeanCoordinates w x i, 0)
    let z := kpSelectedArchimedeanGridProductCoordinates w x ⟨q, Finset.mem_univ _⟩
    let u := (inversionCoordinates w).symm z
    let U : upperUnipotent r (Scal q) := ⟨u.val, inversionUnipotent_le_upperUnipotent w u.property⟩
    D.coverMap (D.restrictIn {place q} (kpIntertwiningUnipotentFamily D hA w Y)) =
      (kpArchimedeanUpperSplitting D hA q U : E) := by
  intro Y z u U
  let UA := borelMatrixUpperUnipotent (weylInversionMatrix w Y)
  let UB := (P q).upperUnipotentInclusion U
  have hmap : Matrix.GeneralLinearGroup.map
      ((P q).ringEquiv.toRingHom.comp (kpAdeleEval (place q))) UA.val = U.val := by
    have he (i : InversionRoot w) : ((P q).ringEquiv.toRingHom.comp (kpAdeleEval (place q)))
        (Y (inversionEquiv w i)) = z i := (gridProductCoordinates_apply w x q i).symm
    exact (map_inversionUnipotentElement ((P q).ringEquiv.toRingHom.comp (kpAdeleEval (place q))) w Y).trans
      (congrArg (fun y => ((inversionCoordinates (F := Scal q) w).symm y).val) (funext he))
  have harg : D.restrictIn {place q} (kpUnipotentLocalFamily D hA UA) = kpUnipotentLocalFamily D hA UB := by
    apply RestrictedProduct.ext
    intro j
    by_cases hj : j = place q
    · subst j
      rw [RestrictedProductCocycleData.restrictIn_apply_of_mem _ (mem_singleton _),
        kpUnipotentLocalFamily_apply, kpUnipotentLocalFamily_apply]
      congr 1
      apply Subtype.ext
      rw [kpUpperUnipotentEval_val, kpUpperUnipotentEval_val]
      change kpAdelicGLEval r (place q) UA.val = kpAdelicGLEval r (place q) ((P q).inclusion r U.val)
      rw [kpAdelicGLEval_inclusion_self]
      apply Units.ext
      ext i j
      apply (P q).ringEquiv.injective
      change (P q).ringEquiv (kpAdeleEval (place q) (UA.val i j)) =
        (P q).ringEquiv ((P q).ringEquiv.symm (U.val i j))
      rw [RingEquiv.apply_symm_apply]
      exact congrArg (fun g : GeneralLinear r (Scal q) => g i j) hmap
    · rw [RestrictedProductCocycleData.restrictIn_apply_of_notMem
        (S := ({place q} : Set Places)) _ hj,
        kpUnipotentLocalFamily_apply, ← map_one (kpLocalUpperUnipotentLift D hA j)]
      congr 1
      apply Subtype.ext
      rw [kpUpperUnipotentEval_val]
      exact (kpAdelicGLEval_inclusion_of_ne (P q) U.val j hj).symm
  change D.coverMap (D.restrictIn {place q} (kpUnipotentLocalFamily D hA UA)) = _
  rw [harg]
  exact coverMap_kpUnipotentLocalFamily_place D hA q U

/-- At every selected archimedean inversion tuple the single adelic argument
is the product of the lifted local arguments followed by the archimedean right multiplier. -/
def KPSelectedArchimedeanGridProductStatement : Prop :=
  ∀ (w : W) (a : D.RestrictedLocalCovers) (ha : p (D.coverMap a) = permutation r (Adeles K) w⁻¹)
    (g : D.RestrictedLocalCovers) (x : XG(w)),
    (kpArchimedeanIntertwiningArgument D hA w a g (kpSelectedArchimedeanCoordinates w x)).val =
      kpPartialArchimedeanInversionArgument D hA Finset.univ (fun _ => w) (kpSelectedGridWeylLift D w a ha)
        (kpSelectedArchimedeanGridProductCoordinates w x) * D.coverMap (D.restrictIn S∞ g)

theorem kpSelectedArchimedeanGridProduct : KPSelectedArchimedeanGridProductStatement D hA := by
  intro w a ha g x
  let Y (i : J(w)) : Adeles K := (kpSelectedArchimedeanCoordinates w x i, 0)
  let U := kpIntertwiningUnipotentFamily D hA w Y
  let z := kpSelectedArchimedeanGridProductCoordinates w x
  let b := kpSelectedGridWeylLift D w a ha
  let A (q : I) := kpArchimedeanLocalInversionArgument D hA q w (b q) (z ⟨q, Finset.mem_univ _⟩)
  change D.coverMap (D.restrictIn S∞ ((a * U) * g)) = _
  rw [map_mul, map_mul, coverMap_restrictIn_archimedean_eq_list_prod D (a * U)]
  congr 1
  have hp (q : I) : kpInfinitePlaceOfIndex q = (P q).place := by cases q <;> rfl
  have hs (q : I) : D.coverMap (D.restrictIn {Sum.inr (kpInfinitePlaceOfIndex q)} (a * U)) = (A q : E) := by
    rw [hp, map_mul, map_mul]
    have he := restriction_kpIntertwiningUnipotentFamily_grid D hA w x q
    change D.coverMap (D.restrictIn {place q} U) = _ at he
    rw [he]
    change kpInfinitePlaceWeylLift D a (P q).place * _ = _
    simp only [A, kpArchimedeanLocalInversionArgument, Subgroup.coe_mul]
    rfl
  calc
    _ = ((Finset.univ.toList : List I).map (fun q => (A q : E))).prod := by
      apply congrArg List.prod
      congr 1
      exact funext hs
    _ = _ := by
      change _ = kpArchimedeanCoverProduct D Finset.univ
        (fun q => if hq : q ∈ (Finset.univ : Finset I) then
          kpArchimedeanLocalInversionArgument D hA q w (b q) (z ⟨q, hq⟩) else 1)
      simp only [Finset.mem_univ, dite_true, ← show ∀ q : I, kpArchimedeanLocalInversionArgument D hA q w (b q)
        (z ⟨q, Finset.mem_univ _⟩) = A q from fun _ => rfl, kpArchimedeanCoverProduct]
      have hp := Finset.noncommProd_toFinset (Finset.univ.toList : List I) (fun q => (A q : E))
        (fun q _ j _ h => kpCommute_archimedeanCoveredFactors D h _ _) (Finset.nodup_toList _)
      simpa only [Finset.toList_toFinset] using hp.symm

/-- The right multiplier in the archimedean grid is purely archimedean. -/
theorem finite_projection_kpSelectedArchimedeanGridRight (g : D.RestrictedLocalCovers) :
    AdelicGL.finite K r (p (D.coverMap (D.restrictIn S∞ g))) = 1 := by
  rw [projection_coverMap_restrictIn]
  apply Units.ext
  apply Matrix.ext
  intro i j
  change ((idempotentRestrict (kpPlaceSetIdempotent S∞) (kpPlaceSetIdempotent_mul_self S∞)
    (p (D.coverMap g))) i j).2 = (1 : Matrix (Fin r) (Fin r) (FiniteAdeles K)) i j
  rw [idempotentRestrict_apply, kpPlaceSetIdempotent_archimedeanPlaces]
  by_cases hij : i = j <;> simp [Matrix.one_apply, hij]

/-- In the reindexed coordinates the grid kernel is the partial inversion integrand of
the flat family of the section translated by the finite grid lift. -/
theorem kpSelectedArchimedeanGridKernel_eq_partial (S : Finset (Langlands.Global.FinitePlace K))
    (f : E → ℂ) (ν : Fin r → ℂ) (w : W) (a g : D.RestrictedLocalCovers)
    (ha : p (D.coverMap a) = permutation r (Adeles K) w⁻¹)
    (z : ∀ q : S, (D.localCocycle (.inl q.val)).Extension) (x : XG(w)) :
    kpSelectedArchimedeanGridKernel D hA S f ν w a g z x =
      flatBorelFamily p (Whittaker.rightTranslation ℂ E (D.coverMap (kpSelectedFiniteGridLift D S z)) f) ν
        (kpPartialArchimedeanInversionArgument D hA Finset.univ (fun _ => w) (kpSelectedGridWeylLift D w a ha)
          (kpSelectedArchimedeanGridProductCoordinates w x) * D.coverMap (D.restrictIn S∞ g)) := by
  rw [kpSelectedArchimedeanGridKernel_eq_flat_rightTranslation D hA S f ν w a g z x,
    kpSelectedArchimedeanGridProduct D hA w a ha g x]

end Langlands.KazhdanPatterson
