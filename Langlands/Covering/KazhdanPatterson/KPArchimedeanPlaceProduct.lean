import Langlands.Covering.KazhdanPatterson.KPArchimedeanPlaceUpperLift
import Langlands.Covering.KazhdanPatterson.KPSimpleRootPlaceArguments
import Langlands.Global.ArchimedeanPlaceHaar
import Langlands.Group.GL.InversionUnipotentHaar
import Langlands.LocalFactor.ArchimedeanScaling
import Mathlib.MeasureTheory.Constructions.Pi

/-! # Products of lifted archimedean inversion arguments -/

noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.KazhdanPatterson

open _root_.MeasureTheory
open Langlands.Covering.GenuineAutomorphic Langlands.GeneralLinear Langlands.Global
open Langlands.LocalFactor.Archimedean
open NormalizedTwoCocycle.Extension (projection)
open scoped Classical RestrictedProduct Matrix.Norms.Operator

attribute [local instance] trivialCoefficientAction

universe u v

variable {K : Type u} [Field K] [NumberField K]

local notation "I" => ArchimedeanPlaceIndex K
local notation "L" => archimedeanPlaceScalar K

set_option synthInstance.checkSynthOrder false in
instance archimedeanPlaceScalarRCLike (q : I) : RCLike (L q) := by
  cases q with
  | inl v => exact inferInstanceAs (RCLike ℝ)
  | inr v => exact inferInstanceAs (RCLike ℂ)

set_option synthInstance.checkSynthOrder false in
instance archimedeanPlaceScalarBorelSpace (q : I) : BorelSpace (L q) := by
  cases q with
  | inl v => exact inferInstanceAs (BorelSpace ℝ)
  | inr v => exact inferInstanceAs (BorelSpace ℂ)

set_option synthInstance.checkSynthOrder false in
instance archimedeanPlaceScalarSecondCountable (q : I) : SecondCountableTopology (L q) := by
  cases q with
  | inl v => exact inferInstanceAs (SecondCountableTopology ℝ)
  | inr v => exact inferInstanceAs (SecondCountableTopology ℂ)

/-- Local coordinates indexed by all real and complex places together. -/
def kpArchimedeanPlaceModel (q : I) : ArchimedeanPlaceModel K (L q) :=
  match q with
  | .inl v => .ofIsReal v.property
  | .inr v => .ofIsComplex v.property

omit [NumberField K] in
private theorem kpArchimedeanPlaceModel_place_injective :
    Function.Injective (fun q : I => (kpArchimedeanPlaceModel q).place) := by
  rintro (q | q) (j | j) h
  · exact congrArg Sum.inl (Subtype.ext h)
  · exact ((NumberField.InfinitePlace.not_isReal_iff_isComplex.mpr j.property)
      ((show q.val = j.val from h) ▸ q.property)).elim
  · exact ((NumberField.InfinitePlace.not_isReal_iff_isComplex.mpr q.property)
      ((show q.val = j.val from h).symm ▸ j.property)).elim
  · exact congrArg Sum.inr (Subtype.ext h)

/-- At the real places use Lebesgue measure, and at the complex places
use twice planar Lebesgue measure. -/
def kpArchimedeanScalarMeasure (q : I) : Measure (L q) :=
  match q with
  | .inl _ => volume
  | .inr _ => complexStandardMeasure.measure

instance kpArchimedeanScalarMeasure_isAddHaarMeasure (q : I) :
    (kpArchimedeanScalarMeasure q).IsAddHaarMeasure := by
  cases q
  · exact inferInstanceAs ((volume : Measure ℝ).IsAddHaarMeasure)
  · exact complexStandardMeasure.isAddHaar

variable {n r : ℕ} [NeZero n] {A : Type v} [CommGroup A]
  (D : RestrictedProductCocycleData (adelicTameLinearLevel (kpNumberFieldIntegralRings (K := K))
    (kpNumberFieldTamePlaces (K := K) n) r) A)
  (hA : ∀ a : A, a ^ n = 1)

set_option quotPrecheck false

local notation "E" => D.cocycle.Extension
local notation "p" => kpNumberFieldAdelicProjection D
local notation "P" q:max => (kpArchimedeanPlaceModel q)
local notation "V" q:max => (P q).coveredFactor p
local notation "Q" q:max => (P q).coveredFactorProjection p
local notation "W" => Equiv.Perm (Fin r)

set_option quotPrecheck true

/-- The factors above two distinct infinite places commute. -/
theorem kpCommute_archimedeanCoveredFactors {q j : I} (h : q ≠ j) (a : V q) (b : V j) :
    Commute (a : E) (b : E) := by
  apply kpCommute_of_disjoint_projection D
  intro v
  have hne := kpArchimedeanPlaceModel_place_injective.ne h
  by_cases hv : v = Sum.inr (P q).place
  · right
    rw [← (P j).inclusion_coveredFactorProjection p b]
    exact kpAdelicGLEval_inclusion_of_ne (P j) _ _ (fun h => hne (Sum.inr_injective (hv.symm.trans h)))
  · left
    rw [← (P q).inclusion_coveredFactorProjection p a]
    exact kpAdelicGLEval_inclusion_of_ne (P q) _ _ hv

private theorem kpArchimedeanCoverPairwise (s : Finset I) (a : ∀ q : I, V q) :
    (s : Set I).Pairwise (Function.onFun Commute (fun q => (a q : E))) :=
  fun _ _ _ _ h => kpCommute_archimedeanCoveredFactors D h _ _

/-- Multiply a family supported in the individual archimedean factors. -/
def kpArchimedeanCoverProduct (s : Finset I) (a : ∀ q : I, V q) : E :=
  s.noncommProd (fun q => (a q : E)) (kpArchimedeanCoverPairwise D s a)

theorem kpArchimedeanCoverProduct_insert (s : Finset I) (a : ∀ q : I, V q) {q : I}
    (hq : q ∉ s) :
    kpArchimedeanCoverProduct D (insert q s) a = (a q : E) * kpArchimedeanCoverProduct D s a :=
  Finset.noncommProd_insert_of_notMem s q (fun q => (a q : E)) _ hq

theorem kpArchimedeanCoverProduct_erase_mul (s : Finset I) (a : ∀ q : I, V q) {q : I}
    (hq : q ∈ s) :
    kpArchimedeanCoverProduct D (s.erase q) a * (a q : E) = kpArchimedeanCoverProduct D s a :=
  Finset.noncommProd_erase_mul s hq (fun q => (a q : E)) _

theorem kpArchimedeanCoverProduct_mul (s : Finset I) (a b : ∀ q : I, V q) :
    kpArchimedeanCoverProduct D s (a * b) =
      kpArchimedeanCoverProduct D s a * kpArchimedeanCoverProduct D s b := by
  exact Finset.noncommProd_mul_distrib (fun q => (a q : E)) (fun q => (b q : E)) _ _
    (fun q _ j _ h => kpCommute_archimedeanCoveredFactors D h _ _)

private theorem archimedeanCoveredFactor_component_of_ne {q j : I} (h : j ≠ q) (b : V j) :
    (P q).component (p (b : E)) = 1 := by
  rw [← (P j).inclusion_coveredFactorProjection p b, ArchimedeanPlaceModel.component,
    MonoidHom.comp_apply, (P j).completionComponent_inclusion_of_ne _
      (kpArchimedeanPlaceModel_place_injective.ne h.symm), map_one]

theorem finite_projection_kpArchimedeanCoverProduct (s : Finset I) (a : ∀ q : I, V q) :
    AdelicGL.finite K r (p (kpArchimedeanCoverProduct D s a)) = 1 := by
  change ((AdelicGL.finite K r).toMonoidHom.comp p)
    (kpArchimedeanCoverProduct D s a) = 1
  rw [kpArchimedeanCoverProduct, Finset.map_noncommProd]
  rw [Finset.noncommProd_eq_pow_card _ _ _ 1, one_pow]
  intro q _
  change AdelicGL.finite K r (p (a q : E)) = 1
  rw [← (P q).inclusion_coveredFactorProjection p (a q), ArchimedeanPlaceModel.finite_inclusion]

theorem component_kpArchimedeanCoverProduct (s : Finset I) (a : ∀ q : I, V q) (q : I) :
    (P q).component (p (kpArchimedeanCoverProduct D s a)) =
      if q ∈ s then (Q q) (a q) else 1 := by
  have hnot (t : Finset I) (hq : q ∉ t) :
      (P q).component (p (kpArchimedeanCoverProduct D t a)) = 1 := by
    change ((P q).component.comp p) (kpArchimedeanCoverProduct D t a) = 1
    rw [kpArchimedeanCoverProduct, Finset.map_noncommProd]
    rw [Finset.noncommProd_eq_pow_card _ _ _ 1, one_pow]
    intro j hj
    change (P q).component (p (a j : E)) = 1
    exact archimedeanCoveredFactor_component_of_ne D (q := q) (j := j)
      (fun h => hq (h ▸ hj)) (a j)
  by_cases hq : q ∈ s
  · rw [ite_eq_left hq, ← kpArchimedeanCoverProduct_erase_mul D s a hq, map_mul, map_mul,
      hnot _ (Finset.notMem_erase _ _), one_mul, ← (P q).inclusion_coveredFactorProjection p (a q),
      ArchimedeanPlaceModel.component_inclusion]
  · rw [ite_eq_right hq, hnot s hq]

/-- The product parameterized by local inversion coordinates, with each
field's standard additive measure. -/
abbrev KPArchimedeanInversionCoordinates (w : I → W) :=
  ∀ q : I, InversionRoot (w q) → L q

abbrev kpArchimedeanInversionMeasure (w : I → W) :
    Measure (KPArchimedeanInversionCoordinates w) :=
  Measure.pi fun q => Measure.pi fun _ : InversionRoot (w q) => kpArchimedeanScalarMeasure q

instance kpArchimedeanInversionMeasure_sigmaFinite (w : I → W) :
    SigmaFinite (kpArchimedeanInversionMeasure w) := by
  let (q : I) : SigmaFinite (Measure.pi fun _ : InversionRoot (w q) =>
    kpArchimedeanScalarMeasure q) := Measure.pi.sigmaFinite _
  exact Measure.pi.sigmaFinite _

/-- The canonical upper-unipotent lift in the factor above a single
archimedean place. -/
def kpArchimedeanUpperSplitting (q : I) : upperUnipotent r (L q) →* V q :=
  let hs := kpNumberFieldAdelicProjection_surjective D
  let hc := kpNumberFieldAdelicProjection_ker_le_center D
  let hk := kpNumberFieldAdelicProjection_ker_pow D hA
  (glUpperUnipotentSplitting n (Nat.cast_ne_zero.mpr (NeZero.ne n) : (n : L q) ≠ 0)
    (Q q) ((P q).coveredFactorProjection_surjective p hs)
    ((P q).coveredFactorProjection_ker_le_center p hc)
    ((P q).coveredFactorProjection_ker_pow p hk)).default.val

theorem projection_kpArchimedeanUpperSplitting (q : I) (x : upperUnipotent r (L q)) :
    (Q q) (kpArchimedeanUpperSplitting D hA q x) = x.val :=
  (glUpperUnipotentSplitting n (Nat.cast_ne_zero.mpr (NeZero.ne n) : (n : L q) ≠ 0)
    (Q q) ((P q).coveredFactorProjection_surjective p (kpNumberFieldAdelicProjection_surjective D))
    ((P q).coveredFactorProjection_ker_le_center p (kpNumberFieldAdelicProjection_ker_le_center D))
    ((P q).coveredFactorProjection_ker_pow p (kpNumberFieldAdelicProjection_ker_pow D hA))).default.property x

/-- The argument at one infinite place consists of its inverse Weyl lift
and the canonical upper lift of the inversion matrix. -/
def kpArchimedeanLocalInversionArgument (q : I) (w : W) (b : V q)
    (x : InversionRoot w → L q) : V q :=
  let a := (inversionCoordinates w).symm x
  b * kpArchimedeanUpperSplitting D hA q ⟨a.val, inversionUnipotent_le_upperUnipotent w a.property⟩

theorem projection_kpArchimedeanLocalInversionArgument (q : I) (w : W) (b : V q)
    (x : InversionRoot w → L q) :
    (Q q) (kpArchimedeanLocalInversionArgument D hA q w b x) =
      (Q q) b * ((inversionCoordinates w).symm x).val := by
  rw [kpArchimedeanLocalInversionArgument, map_mul, projection_kpArchimedeanUpperSplitting]

variable [TopologicalSpace D.cocycle.Extension] [IsTopologicalGroup D.cocycle.Extension]

theorem continuous_kpArchimedeanCoverProduct {T : Type*} [TopologicalSpace T] (s : Finset I)
    (a : ∀ q : I, T → V q) (ha : ∀ q, Continuous (fun t => (a q t : E))) :
    Continuous (fun t => kpArchimedeanCoverProduct D s (fun q => a q t)) := by
  induction s using Finset.induction_on with
  | empty => exact continuous_const
  | @insert q s hq ih =>
    simp only [kpArchimedeanCoverProduct_insert D _ _ hq]
    exact (ha q).mul ih

theorem continuous_kpArchimedeanUpperSplitting (hp : IsLocalHomeomorph p) (q : I) :
    Continuous (fun x => (kpArchimedeanUpperSplitting D hA q x : E)) := by
  have hPc : Continuous ((P q).inclusion r) :=
    (AdelicGL.ofInfinite K r).continuous.comp ((archimedeanGLCoordinates K r).symm.continuous.comp
      (P q).contMDiff_mixedInclusion.continuous)
  have hP : Continuous (P q).upperUnipotentInclusion :=
    (hPc.comp continuous_subtype_val).subtype_mk _
  let hs := kpNumberFieldAdelicProjection_surjective D
  let hc := kpNumberFieldAdelicProjection_ker_le_center D
  let hk := kpNumberFieldAdelicProjection_ker_pow D hA
  have he := kpArchimedeanPlaceUpperLift (P q) p n (NeZero.pos n) hs hc hk
  change Continuous ((V q).subtype.comp (kpArchimedeanUpperSplitting D hA q))
  rw [show (V q).subtype.comp (kpArchimedeanUpperSplitting D hA q) = _ from he]
  exact (continuous_borelUnipotentSplitting (NeZero.pos n) hc hk hs hp).comp hP

theorem continuous_kpArchimedeanLocalInversionArgument (hp : IsLocalHomeomorph p)
    (q : I) (w : W) (b : V q) :
    Continuous (fun x => (kpArchimedeanLocalInversionArgument D hA q w b x : E)) := by
  simp only [kpArchimedeanLocalInversionArgument, Subgroup.coe_mul]
  exact continuous_const.mul ((continuous_kpArchimedeanUpperSplitting D hA hp q).comp
    ((continuous_subtype_val.comp (inversionCoordinates w).symm.continuous).subtype_mk _))

/-- The joint inversion argument has the expected local projections and
trivial finite projection. -/
def KPArchimedeanPlaceProductStatement : Prop :=
  have := ‹IsTopologicalGroup E›
  IsLocalHomeomorph p →
  ∀ (w : I → W) (b : ∀ q, V q),
    (∀ q, (Q q) (b q) = (permutation r (L q) (w q))⁻¹) →
    let g (x : KPArchimedeanInversionCoordinates w) :=
      kpArchimedeanCoverProduct D Finset.univ
        (fun q => kpArchimedeanLocalInversionArgument D hA q (w q) (b q) (x q))
    Continuous g ∧ (∀ x, AdelicGL.finite K r (p (g x)) = 1) ∧
      ∀ x q, (P q).component (p (g x)) =
        (permutation r (L q) (w q))⁻¹ * ((inversionCoordinates (w q)).symm (x q)).val

theorem kpArchimedeanPlaceProduct : KPArchimedeanPlaceProductStatement D hA := by
  intro hp w b hb g
  refine ⟨continuous_kpArchimedeanCoverProduct D _ _ (fun q => ?_), fun x =>
    finite_projection_kpArchimedeanCoverProduct D _ _, ?_⟩
  · exact (continuous_kpArchimedeanLocalInversionArgument D hA hp q _ _).comp (continuous_apply q)
  · intro x q
    dsimp only [g]
    rw [component_kpArchimedeanCoverProduct D _ _ q, ite_eq_left (Finset.mem_univ _),
      projection_kpArchimedeanLocalInversionArgument, hb]

end Langlands.KazhdanPatterson
