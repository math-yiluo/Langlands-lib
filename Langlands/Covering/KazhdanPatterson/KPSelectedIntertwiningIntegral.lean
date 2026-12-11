import Langlands.Covering.KazhdanPatterson.KPSelectedPlaceProductHaar
import Langlands.Covering.KazhdanPatterson.KPSelectedPlaceRegroup
import Langlands.Covering.KazhdanPatterson.KPIntertwiningTailFactorization
import Langlands.Covering.KazhdanPatterson.KPSimpleSelectedIntegral
import Langlands.Covering.KazhdanPatterson.KPAdelePlaceHaarSplitting
import Langlands.Covering.KazhdanPatterson.KPWeylInversionMatrixContinuity
import Langlands.Covering.KazhdanPatterson.KPEisensteinFlatCenterCharacter

/-! # The selected-place intertwining integral in local coordinates -/

noncomputable section

set_option autoImplicit false

namespace Langlands.KazhdanPatterson

open Filter _root_.MeasureTheory Set
open NumberField hiding FinitePlace InfinitePlace
open Langlands.Covering.GenuineAutomorphic Langlands.GeneralLinear Langlands.Global
open Langlands.Global.AdelicCoordinateExhaustion
open Langlands.Global.RankinSelbergGlobal.RectangleTate Langlands.LocalFactor.Archimedean
open NormalizedTwoCocycle.Extension (projection)
open scoped Classical

attribute [local instance] trivialCoefficientAction completionMeasurableSpace completionBorelSpace
  completionSecondCountable completionLocallyCompact

universe u v

variable {K : Type u} [Field K] [NumberField K]

local notation "V" => KTheory.NumberFieldPlace K
local notation "L" => KTheory.placeCompletion K
local notation "R" => Subtype (NumberField.InfinitePlace.IsReal (K := K))
local notation "C" => Subtype (NumberField.InfinitePlace.IsComplex (K := K))
set_option quotPrecheck false in
local notation "RootFirst(" S ")" => (mixedEmbedding.mixedSpace K × (∀ q : S, FiniteCompletion K q.val))
set_option quotPrecheck false in
local notation "PlaceFirst(" S ", " ι ")" =>
  (((R → ι → ℝ) × (C → ι → ℂ)) × (∀ q : S, ι → FiniteCompletion K q.val))

private local instance : MeasurableSpace (Adeles K) := borel _
private local instance : BorelSpace (Adeles K) := ⟨rfl⟩

/-- Put the selected coordinates into an adele, with zero at all omitted places. -/
def kpSelectedPlaceAdele (S : Finset (FinitePlace K)) (b : RootFirst(S)) : Adeles K :=
  ∑ q : kpSelectedCoverPlaces S, kpAdeleSingle q.1 (kpSelectedCoverCoordinates S b q)

private theorem continuous_kpSelectedPlaceAdele (S : Finset (FinitePlace K)) :
    Continuous (kpSelectedPlaceAdele S) := by
  exact continuous_finsetSum _ fun q _ =>
    (continuous_kpAdeleSingle q.1).comp ((continuous_apply q).comp
      (continuous_kpSelectedCoverCoordinates S))

/-- At a selected place, the inserted adele has the specified local coordinate. -/
theorem kpAdeleEval_kpSelectedPlaceAdele (S : Finset (FinitePlace K))
    (b : RootFirst(S)) (q : kpSelectedCoverPlaces S) :
    kpAdeleEval q.1 (kpSelectedPlaceAdele S b) = kpSelectedCoverCoordinates S b q := by
  rw [kpSelectedPlaceAdele, map_sum, Finset.sum_eq_single q]
  · exact kpAdeleEval_kpAdeleSingle_self q.1 _
  · intro j _ hjq
    rw [kpAdeleEval_kpAdeleSingle, Pi.single_eq_of_ne (Ne.symm (Subtype.val_injective.ne hjq))]
  · simp

private theorem kpPlaceSetIdempotent_mul_kpSelectedPlaceAdele (S : Finset (FinitePlace K))
    (a : Adeles K) :
    kpPlaceSetIdempotent (kpSelectedCoverPlaces S : Set V) *
        kpSelectedPlaceAdele S (kpSelectedPlaceCoordinates S a) =
      kpPlaceSetIdempotent (kpSelectedCoverPlaces S : Set V) * a := by
  apply (kpNumberFieldAdeleEquiv (K := K)).symm.injective
  apply RestrictedProduct.ext
  intro q
  change kpAdeleEval q (_ * _) = kpAdeleEval q (_ * _)
  simp only [map_mul]
  by_cases hq : q ∈ kpSelectedCoverPlaces S
  · rw [kpAdeleEval_kpSelectedPlaceAdele S _ ⟨q, hq⟩, kpSelectedCoverCoordinates_adele]
  · rw [kpAdeleEval_kpPlaceSetIdempotent_of_notMem hq, zero_mul, zero_mul]

variable {n r : ℕ} [NeZero n] {A : Type v} [CommGroup A]
  (D : RestrictedProductCocycleData (adelicTameLinearLevel (kpNumberFieldIntegralRings (K := K))
    (kpNumberFieldTamePlaces (K := K) n) r) A)
  (hA : ∀ a : A, a ^ n = 1)

local notation "p" => kpNumberFieldAdelicProjection (n := n) D
local notation "E" => D.cocycle.Extension
local notation "I(" w ")" => permutationInversions r w⁻¹

/-- The selected intertwining integrand with its inversion coordinates grouped by place. -/
def kpSelectedIntertwiningLocalIntegrand (S : Finset (FinitePlace K)) (f : E → ℂ) (ν : Fin r → ℂ)
    (w : Equiv.Perm (Fin r)) (a x : D.RestrictedLocalCovers) (b : PlaceFirst(S, ↥(I(w)))) : ℂ :=
  kpIntertwiningSelectedFactor D hA (kpSelectedCoverPlaces S) f ν w a x fun i =>
    kpSelectedPlaceAdele S ((fun q => b.1.1 q i, fun q => b.1.2 q i), fun q => b.2 q i)

variable [∀ q, TopologicalSpace (D.localCocycle q).Extension]
  [∀ q, IsTopologicalGroup (D.localCocycle q).Extension]
  (hOpen : ∀ᶠ q in cofinite, IsOpen (D.liftedLevel q : Set (D.localCocycle q).Extension))
  (hπ : ∀ q, IsLocalHomeomorph (projection (D.localCocycle q)))

include hOpen hπ in
private theorem continuous_coverMap_kpIntertwiningUnipotentFamily
    (σ : RationalGL K r →* E) (hσ : ∀ γ, p (σ γ) = AdelicGL.rational K r γ)
    (w : Equiv.Perm (Fin r)) :
    letI := D.adelicTopology
    Continuous (fun y : I(w) → Adeles K => D.coverMap (kpIntertwiningUnipotentFamily D hA w y)) := by
  let _ := D.adelicTopology
  let _ := D.adelic_isTopologicalGroup hOpen
  let U := kpNumberFieldUnipotentLiftFamily (n := n) D hOpen hπ σ hA hσ
  have hlift (y : I(w) → Adeles K) : D.coverMap (kpIntertwiningUnipotentFamily D hA w y) =
      borelUnipotentLift U (weylInversionMatrix w y) := by
    rw [borelUnipotentLift_eq_coverMap_kpUnipotentLocalFamily (n := n) D hA hOpen hπ σ hσ]
    rfl
  simp_rw [hlift]
  exact continuous_borelUnipotentLift_weylInversionMatrix U w

include hOpen hπ in
private theorem continuous_kpSelectedIntertwiningArgument
    (σ : RationalGL K r →* E) (hσ : ∀ γ, p (σ γ) = AdelicGL.rational K r γ)
    (S : Finset V) (w : Equiv.Perm (Fin r)) (a x : D.RestrictedLocalCovers) :
    letI := D.adelicTopology
    Continuous (fun y : I(w) → Adeles K =>
      D.coverMap (D.restrictIn (S : Set V) a *
        kpIntertwiningUnipotentFamily D hA w (kpPlaceSetIdempotent (S : Set V) • y) *
        D.restrictIn (S : Set V) x)) := by
  let _ := D.adelicTopology
  let _ := D.adelic_isTopologicalGroup hOpen
  have hcut : Continuous (fun (y : I(w) → Adeles K) => (kpPlaceSetIdempotent (S : Set V)) • y) :=
    continuous_pi fun i => continuous_const.mul (continuous_apply i)
  have hU := continuous_coverMap_kpIntertwiningUnipotentFamily D hA hOpen hπ σ hσ w
  simp only [map_mul]
  exact (continuous_const.mul (hU.comp hcut)).mul continuous_const

include hOpen hπ in
private theorem continuous_kpIntertwiningSelectedFactor
    (σ : RationalGL K r →* E) (hσ : ∀ γ, p (σ γ) = AdelicGL.rational K r γ)
    (S : Finset V) {f : E → ℂ} (hf : @Continuous _ _ D.adelicTopology _ f)
    (ν : Fin r → ℂ) (w : Equiv.Perm (Fin r)) (a x : D.RestrictedLocalCovers) :
    Continuous (kpIntertwiningSelectedFactor (n := n) D hA S f ν w a x) := by
  let _ := D.adelicTopology
  have hp := kpNumberFieldAdelicProjection_continuous (n := n) D hOpen hπ
  have he := continuous_kpSelectedIntertwiningArgument D hA hOpen hπ σ hσ S w a x
  exact (continuous_flatBorelFamily_apply hp hf ν).comp he

/-- On the adelic unit restrictions the selected intertwining integral is the product integral
in the local inversion coordinates, with one inverse covolume per inversion. -/
def KPSelectedIntertwiningIntegralStatement : Prop :=
  have := ‹∀ q, IsTopologicalGroup (D.localCocycle q).Extension›
  letI := D.adelicTopology
  ∀ (S : Finset (FinitePlace K)) (μ : Measure (Adeles K)), IsCovolumeOneAdeleHaar μ →
  ∀ (μloc : ∀ q : S, Measure (FiniteCompletion K q.val)) [∀ q, (μloc q).IsAddHaarMeasure],
    (∀ q, μloc q (q.val.adicCompletionIntegers K) = 1) →
  ∀ (f : E → ℂ), Continuous f → ∀ (ν : Fin r → ℂ) (w : Equiv.Perm (Fin r))
    (a x : D.RestrictedLocalCovers),
    (∫ y in integralOutside I(w) S,
        kpIntertwiningSelectedFactor D hA (kpSelectedCoverPlaces S) f ν w a x y
        ∂(Measure.pi fun _ : I(w) => μ)) =
      ((kpSelectedPlaceCovolume K)⁻¹ ^ Fintype.card ↥(I(w)) : ℝ) *
        ∫ b, kpSelectedIntertwiningLocalIntegrand D hA S f ν w a x b
        ∂(((Measure.pi fun _ : R => Measure.pi fun _ : I(w) => (volume : Measure ℝ)).prod
          (Measure.pi fun _ : C => Measure.pi fun _ : I(w) => complexStandardMeasure.measure)).prod
          (Measure.pi fun q : S => Measure.pi fun _ : I(w) => μloc q))

include hOpen hπ in
set_option maxHeartbeats 600000 in
theorem kpSetIntegralSelectedIntertwining
    (σ : RationalGL K r →* E) (hσ : ∀ γ, p (σ γ) = AdelicGL.rational K r γ) :
    KPSelectedIntertwiningIntegralStatement (n := n) D hA := by
  intro S μ hμ μloc hhaar hμloc f hf ν w a x
  let : SecondCountableTopology (Adeles K) := adeles_secondCountableTopology K
  let G := kpSelectedIntertwiningLocalIntegrand D hA S f ν w a x
  let y (b : PlaceFirst(S, ↥(I(w)))) (i : I(w)) :=
    kpSelectedPlaceAdele S ((fun q => b.1.1 q i, fun q => b.1.2 q i), fun q => b.2 q i)
  have hy : Measurable y := by
    refine Measurable.of_eval fun i => (continuous_kpSelectedPlaceAdele S).measurable.comp ?_
    refine ((Measurable.of_eval fun q => ?_).prodMk (Measurable.of_eval fun q => ?_)).prodMk
      (Measurable.of_eval fun q => ?_)
    · exact (measurable_pi_apply i).comp ((measurable_pi_apply q).comp measurable_fst.fst)
    · exact (measurable_pi_apply i).comp ((measurable_pi_apply q).comp measurable_fst.snd)
    · exact (measurable_pi_apply i).comp ((measurable_pi_apply q).comp measurable_snd)
  have hG : Measurable G := by
    exact (continuous_kpIntertwiningSelectedFactor (n := n) D hA hOpen hπ σ hσ
      (kpSelectedCoverPlaces S) hf ν w a x).measurable.comp hy
  have hregroup : KPSelectedPlaceRegroupStatement ↥(I(w)) μloc :=
    measurePreserving_kpSelectedPlaceRegroup _ μloc
  have hfun (y : I(w) → Adeles K) :
      G (kpSelectedPlaceRegroup _ (fun i => kpSelectedPlaceCoordinates S (y i))) =
        kpIntertwiningSelectedFactor D hA (kpSelectedCoverPlaces S) f ν w a x y := by
    have hcut : kpPlaceSetIdempotent (kpSelectedCoverPlaces S : Set V) •
        (fun i : I(w) => kpSelectedPlaceAdele S (kpSelectedPlaceCoordinates S (y i))) =
        kpPlaceSetIdempotent (kpSelectedCoverPlaces S : Set V) • y := by
      funext i
      exact kpPlaceSetIdempotent_mul_kpSelectedPlaceAdele S (y i)
    simp only [G, kpSelectedIntertwiningLocalIntegrand, kpSelectedPlaceRegroup,
      kpIntertwiningSelectedFactor]
    rw [show (fun i : I(w) => kpSelectedPlaceAdele S
        ((fun q => (kpSelectedPlaceCoordinates S (y i)).1.1 q,
          fun q => (kpSelectedPlaceCoordinates S (y i)).1.2 q),
          fun q => (kpSelectedPlaceCoordinates S (y i)).2 q)) =
      (fun i : I(w) => kpSelectedPlaceAdele S (kpSelectedPlaceCoordinates S (y i))) from rfl, hcut]
  calc
    _ = ∫ y in integralOutside I(w) S,
        (G ∘ kpSelectedPlaceRegroup ↥(I(w))) (fun i => kpSelectedPlaceCoordinates S (y i))
        ∂(Measure.pi fun _ : I(w) => μ) := by
      simp only [Function.comp_apply, hfun]
    _ = _ := by
      rw [kpSetIntegralSelectedPlaceProductHaar hμ μloc hμloc (hG.comp hregroup.measurable)]
      congr 1
      simp only [Function.comp_apply]
      rw [← integral_map_of_stronglyMeasurable hregroup.measurable hG.stronglyMeasurable,
        hregroup.map_eq]

end Langlands.KazhdanPatterson
