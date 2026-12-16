import Langlands.Covering.KazhdanPatterson.KPLinearFixedType
import Langlands.Covering.KazhdanPatterson.KPCellProjectionLevel

/-! # Evaluation of projected linear cuspidal weights -/

noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 8192

open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj

namespace Langlands.KazhdanPatterson

open Langlands.Global Langlands.Global.AdelicGroupPoints Langlands.GroupScheme
open Langlands.Global.RestrictionSplitCentre Langlands.Automorphic Langlands.TraceFormula
open Langlands.Analysis Langlands.Analysis.OperatorIdeals Langlands.HarmonicAnalysis
open DiscreteHeckeIsolation GeneralLinearLocalChart ArchimedeanGL GroupSchemeFunctions
open Langlands.Correspondence CompletionPadic
open Hecke.TestFunction Langlands.Unramified GeneralLinear.BlockShape
open scoped Classical
open private Langlands.KazhdanPatterson.distribution_eq_zero_of_fixed_subsingleton from
  Langlands.Covering.KazhdanPatterson.KPCellProjectionLevel

/-- For a term with a nonzero product all the level conditions hold. The
auxiliary factors can then be evaluated just on this restricted set. -/
theorem kpCellProduct {P : Type} [Fintype P] [DecidableEq P]
    (U : Finset P) (b w : P → ℂ) (L : Prop) (R : P → Prop) (z : ℂ)
    (hL : (∏ p, b p) ≠ 0 → L)
    (hb : L → ∀ p ∈ U, b p = if R p then w p else 0) :
    (∏ p, b p) * z = if L ∧ ∀ p ∈ U, R p
      then (∏ p ∈ U, w p) * (∏ p ∈ Uᶜ, b p) * z else 0 := by
  split_ifs with h
  · rw [← Finset.prod_mul_prod_compl U b]
    have he : ∏ p ∈ U, b p = ∏ p ∈ U, w p := Finset.prod_congr rfl fun p hp =>
      (hb h.1 p hp).trans (ite_eq_left (h.2 p hp))
    rw [he]
  · suffices h0 : ∏ p, b p = 0 by rw [h0, zero_mul]
    by_contra hn
    refine h ⟨hL hn, fun p hp => ?_⟩
    by_contra hm
    exact hn (Finset.prod_eq_zero (Finset.mem_univ p) ((hb (hL hn) p hp).trans (ite_eq_right hm)))

/-- A bi-invariant test sees only representations with vectors at its level. -/
theorem kpFixed_of_distribution_ne_zero {G W : Type} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [T2Space G] [LocallyCompactSpace G] [TotallyDisconnectedSpace G]
    [MeasurableSpace G] [BorelSpace G] [AddCommGroup W] [Module ℂ W]
    (ν₁ : Measure G) [ν₁.IsHaarMeasure] (ρ : Representation ℂ G W) (ha : IsAdmissible ρ)
    {J : OpenSubgroup G} {f : SchwartzBruhat G} (hf : f ∈ biInvariant J.toSubgroup J.toSubgroup)
    (hne : Character.distribution ν₁ ρ ha f ≠ 0) : Nontrivial (fixedVectors ρ J.toSubgroup) := by
  by_contra h
  exact hne (Langlands.KazhdanPatterson.distribution_eq_zero_of_fixed_subsingleton ν₁ ρ ha hf h)

local instance (K : Type) [Field K] (n : ℕ) :
    IsAffine (GroupScheme.GeneralLinear.groupScheme (Fin n) (CommRingCat.of K)).X.left :=
  GroupScheme.GeneralLinear.isAffine_groupScheme (Fin n) (CommRingCat.of K)

local instance (K : Type) [Field K] (n : ℕ) :
    Smooth (GroupScheme.GeneralLinear.groupScheme (Fin n) (CommRingCat.of K)).X.hom :=
  GroupScheme.GeneralLinear.smoothStatement (Fin n) (CommRingCat.of K)

variable {K : Type} [Field K] [NumberField K] [CompactSpace (AdeleQuotient K)] {r : ℕ}
local instance (p : Global.FinitePlace K) : TotallyDisconnectedSpace (PlaceGroupPoints K
    (GroupScheme.GeneralLinear.groupScheme (Fin (r + 1)) (CommRingCat.of K)) (.inr p)) :=
  GeneralLinearLocalChart.totallyDisconnectedSpace K r p

open OperatorDeterminantSlice
attribute [local instance] kpGlobalLiftRationalGroup kpGlobalLiftContinuousGroup kpGlobalLiftSmoothGroup
  kpGlobalLiftFormsGroup kpGlobalLiftStableGroup kpGlobalLiftOperatorGroup
attribute [local instance] kpLinearFactorsCuspidalComplete
open NumberField IsDedekindDomain KTheory GlobalClassFieldTheory.Reciprocity Classical
attribute [local instance] finitePlaceLocalArtinCompletionValuativeRel
  finitePlaceLocalArtinCompletionIsNonarchimedeanLocalField
open ArchimedeanUnitary Langlands.BaseChange

variable (S : KPLinearIndex K r) (v : Global.FinitePlace K)
set_option hygiene false in
local notation "L" => fun p : Global.FinitePlace K => (HeightOneSpectrum.adicAbv K p).Completion
local notation "M" => fun p : Global.FinitePlace K => GeneralLinear (r + 1) (L p)

local instance (p : Global.FinitePlace K) : MeasurableSpace (M p) := borel _
local instance (p : Global.FinitePlace K) : BorelSpace (M p) := ⟨rfl⟩
local instance (p : Global.FinitePlace K) : T2Space (M p) := LocalFieldTopology.generalLinear_t2Space _ _
local instance (p : Global.FinitePlace K) : LocallyCompactSpace (M p) :=
  LocalFieldTopology.generalLinear_locallyCompactSpace _ _
local instance (p : Global.FinitePlace K) : TotallyDisconnectedSpace (M p) :=
  LocalFieldTopology.generalLinear_totallyDisconnectedSpace _ _

variable (u : ∀ p : Global.FinitePlace K, FiniteCompletion K p ≃+* (HeightOneSpectrum.adicAbv K p).Completion)
  (hu : ∀ p, Continuous (u p) ∧ Continuous (u p).symm) (V : Finset (Global.FinitePlace K))
local instance : MeasurableSpace (InfiniteAdelicGL K (r + 1)) :=
  ArchimedeanGL.borelMeasurableSpace K (r + 1)
local instance : BorelSpace (InfiniteAdelicGL K (r + 1)) :=
  ArchimedeanGL.borelMeasurableSpace_borelSpace K (r + 1)
local instance (p : Global.FinitePlace K) : (kpLinearCompletionHaar u hu r p).IsHaarMeasure :=
  (kpLinearCompletionChart p (u p) (hu p).1 (hu p).2 r).isHaarMeasure_map (localHaar K r p)

variable (d : KPLinearIndex K r → ℝ) (t : ℝ)

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  (π : InfiniteAdelicGL K (r+1) →* (H →L[ℂ] H))

set_option quotPrecheck false
local notation "I₀" => fun p : V => (singletons (r+1)).leviCongruenceOpenSubgroup (L p.val)
local notation "μ₀" => fun p : V => kpLinearCompletionHaar u hu r p.val
local notation "B₀" => fun p : V => kpLinearModel S p.val u hu
local notation "hB₀" => fun p : V => kpLinearModel_admissible S p.val u hu

/-- The ordinary trace assertion of the local cell projections on the images
of the finite set of global competitors. -/
def KPLinearCellValues (π : InfiniteAdelicGL K (r+1) →* (H →L[ℂ] H))
    (J : ∀ p : V, OpenSubgroup (M p.val)) (U : Finset V)
    (a : V → Eigenvalues (r+1)) (f : ∀ p : V, SchwartzBruhat (M p.val)) : Prop :=
  ∀ p ∈ U, ∀ A ∈ (fun T => kpLinearLocalObject T p.val) '' kpLinearFixedType u hu V d t π J,
    Character.distribution (μ₀ p)
      (kpCellOrdinaryModel (padicField p.val) A (u p.val)
        (kpLinearPadicContinuous p.val u hu) (kpLinearPadicContinuous_symm p.val u hu))
      (kpCellOrdinaryModel_admissible _ _ _ _ _) (f p) =
        if HasSphericalSpectrum (padicField p.val) A (a p) then
          ((μ₀ p).real (I₀ p : Set (M p.val)) : ℂ) else 0

omit [CompleteSpace H] in
/-- On the chosen archimedean type, projection replaces the auxiliary
places by a parameter condition and the product of their level volumes. -/
theorem kpLinearRestrictedWeight_cells (J : ∀ p : V, OpenSubgroup (M p.val))
    (U : Finset V) (a : V → Eigenvalues (r+1)) (f : ∀ p : V, SchwartzBruhat (M p.val))
    (g : SmoothCompactKernel K (r+1)) (he : UnitarilyEquivalent (kpLinearInfiniteRepresentation S) π)
    (hf : ∀ p, f p ∈ biInvariant (J p).toSubgroup (J p).toSubgroup)
    (ha : KPLinearCellValues u hu V d t π J U a f) :
    kpLinearRestrictedWeight V g (kpLinearCompletionTests u hu V f) d t (kpLinearClass S) =
      if S ∈ kpLinearFixedType u hu V d t π J ∧
          ∀ p ∈ U, HasSphericalSpectrum (padicField p.val) (kpLinearLocalObject S p.val) (a p) then
        (∏ p ∈ U, ((μ₀ p).real (I₀ p : Set (M p.val)) : ℂ)) *
        (∏ p ∈ Uᶜ, Character.distribution (μ₀ p) (B₀ p) (hB₀ p) (f p)) *
          operatorTrace (kpLinearInfiniteOperator S g) else 0 := by
  by_cases hs : KPLinearSupport r V (kpLinearClass S)
  · by_cases ht : d S = t
    · rw [kpLinearRestrictedWeight_model S u hu V d t g f hs ht]
      refine kpCellProduct U _ _ _ _ _ ?_ ?_
      · intro hn
        refine ⟨hs, ht, he, fun p => kpFixed_of_distribution_ne_zero (μ₀ p) (B₀ p) (hB₀ p)
          (J := J p) (hf p) (fun hz => hn (Finset.prod_eq_zero (Finset.mem_univ p) hz))⟩
      · intro h p hp
        exact ha p hp _ ⟨S, h, rfl⟩
    · obtain ⟨T, hT, _, s, hV, h⟩ := hs
      rw [PositiveRankCuspidalClass.ofFixedRank_injective r hT] at h
      rw [kpLinearRestrictedWeight_apply V g _ d t S h hV, ite_eq_right ht, zero_mul,
        ite_eq_right (fun h' => ht h'.1.2.1)]
  · rw [ite_eq_right (fun h => hs h.1.1)]
    exact not_ne_iff.mp fun hn => hs (kpLinearRestrictedWeight_support V g _ d t _ hn)

end Langlands.KazhdanPatterson
