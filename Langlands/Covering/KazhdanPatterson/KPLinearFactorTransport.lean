import Langlands.Covering.KazhdanPatterson.KPLinearRestrictedWeight
import Langlands.BaseChange.TwistedLocalGroupTransport
import Langlands.BaseChange.ConcordanceRingEquiv

/-! # Linear character distributions in completion coordinates -/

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

local notation "GLG" => GroupScheme.GeneralLinear.groupScheme (Fin (r + 1)) (CommRingCat.of K)

variable (S : KPLinearIndex K r) (v : Global.FinitePlace K)

attribute [local instance] kpLinearFactorsCuspidalComplete

local notation "Gv" => PlaceGroupPoints K GLG (Sum.inr v)
local notation "chart" => localGLHomeomorph K (r + 1) (Sum.inr v)

/-- The nonzero map of a local component into the realization suffices for
identification with the chosen local factor, even at ramified places. -/
theorem kpLinearFactors_equiv {W : Type} [AddCommGroup W] [Module ℂ W]
    (π : Representation ℂ (FiniteLocalGL K (r + 1) v) W)
    (h : IsCuspidalRealizationLocalComponent S.val v π)
    (hs : IsSmooth (π.comp (chart).toMonoidHom))
    (hi : Representation.IsIrreducible (π.comp (chart).toMonoidHom)) :
    Nonempty (Representation.Equiv (π.comp (chart).toMonoidHom) ((kpLinearFactors S).ρ v)) := by
  obtain ⟨χ, hχ, hSχ⟩ := cuspidalSplitCentreUnitaryCentralCharacter K r S.val S.property
  let b := OperatorDeterminantSlice.unitaryForm K (r + 1) S.val.realization (Nat.succ_ne_zero r)
    S.val.cuspidal χ hχ hSχ (memLp_cuspidal_toQuotient_band K S.val)
  have hb : ComputesBandInnerProduct S.val.realization b :=
    OperatorDeterminantSlice.unitaryForm_inner K (r + 1) S.val.realization (Nat.succ_ne_zero r)
      S.val.cuspidal χ hχ hSχ (memLp_cuspidal_toQuotient_band K S.val)
  have hj := exists_canonicalRealizationCompletion K r S.val χ hχ hSχ b hb
    (hasPositiveDescent_of_isTrivialOnSplitCentre K r S.val S.property)
  obtain ⟨j, hj', hjP⟩ := exists_canonicalRealizationLocalIntertwiner K r v hj
  obtain ⟨a, ha⟩ := h.1
  have hne : j.toLinearMap.comp a.toLinearMap ≠ 0 := by
    intro hz
    apply ha
    apply LinearMap.ext
    intro x
    apply hj'
    change (j.toLinearMap.comp a.toLinearMap) x = j.toLinearMap 0
    rw [hz, LinearMap.zero_apply, map_zero]
  obtain ⟨E, hE⟩ := (kpLinearFactors S).localIsotypy v W (π.comp (chart).toMonoidHom) hs hi
    (j.toLinearMap.comp a.toLinearMap) hne (by rintro x ⟨y, rfl⟩; exact hjP ⟨a y, rfl⟩) (by
      intro y x
      exact (congrArg j (a.isIntertwining _ _ (chart y) x)).trans (j.isIntertwining _ _ y (a x)))
  exact ⟨Representation.Equiv.mk E (fun y => LinearMap.ext (hE y))⟩

variable {F : Type} [Field F] [TopologicalSpace F]
  (e : FiniteCompletion K v ≃+* F) (he : Continuous e) (he' : Continuous e.symm)

/-- The matrix chart followed by entrywise change of completion. -/
def kpLinearCompletionChart (r : ℕ) :
    PlaceGroupPoints K (GroupScheme.GeneralLinear.groupScheme (Fin (r + 1)) (CommRingCat.of K))
      (.inr v) ≃ₜ* GeneralLinear (r + 1) F :=
  (localGLHomeomorph K (r + 1) (.inr v)).trans (BaseChange.generalLinearRingEquiv e he he')

variable [IsTopologicalRing F] [T2Space (GeneralLinear (r + 1) F)]
  [LocallyCompactSpace (GeneralLinear (r + 1) F)] [TotallyDisconnectedSpace (GeneralLinear (r + 1) F)]
  [MeasurableSpace (GeneralLinear (r + 1) F)] [BorelSpace (GeneralLinear (r + 1) F)]

local notation "C" => kpLinearCompletionChart v e he he' r

/-- Transport the local trace with the Haar measure and the test in the same chart. -/
theorem kpLinearFactors_distribution {W : Type} [AddCommGroup W] [Module ℂ W]
    (π : Representation ℂ (GeneralLinear (r + 1) F) W) (hπ : IsAdmissible π)
    (hi : π.IsIrreducible)
    (h : IsCuspidalRealizationLocalComponent S.val v (π.comp (Matrix.GeneralLinearGroup.map e.toRingHom)))
    (f : SchwartzBruhat (GeneralLinear (r + 1) F)) :
    letI := (C).isHaarMeasure_map (localHaar K r v)
    Character.distribution (localHaar K r v) ((kpLinearFactors S).ρ v) ((kpLinearFactors S).admissible v)
        (Hecke.TestFunction.pullback (C).toHomeomorph f) =
      Character.distribution ((localHaar K r v).map C) π hπ f := by
  let := (C).isHaarMeasure_map (localHaar K r v)
  have hs := isAdmissible_comp_continuousMulEquiv π C hπ
  have hi' := (isIrreducible_comp_continuousMulEquiv_iff π C).mpr hi
  obtain ⟨E⟩ := kpLinearFactors_equiv S v _ h hs.1 hi'
  have heq := Character.distribution_eq_of_equivariant (localHaar K r v) (π.comp (C).toMonoidHom) hs
    ((kpLinearFactors S).ρ v) ((kpLinearFactors S).admissible v) E.toLinearEquiv
    (E.toIntertwiningMap.isIntertwining _ _)
  rw [← heq, BaseChange.distribution_comp_equiv C _ π hπ hs]
  congr 1
  ext x
  exact congrArg f ((C).apply_symm_apply x)

open NumberField IsDedekindDomain KTheory GlobalClassFieldTheory.Reciprocity Classical
attribute [local instance] finitePlaceLocalArtinCompletionValuativeRel
  finitePlaceLocalArtinCompletionIsNonarchimedeanLocalField

section Completion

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

set_option hygiene false in
local notation "E" => fun p => kpLinearCompletionChart p (u p) (hu p).1 (hu p).2 r

/-- The arithmetic completion Haar measure induced from the integral-volume-one measure. -/
def kpLinearCompletionHaar (r : ℕ) (p : Global.FinitePlace K) :
    Measure (GeneralLinear (r + 1) (HeightOneSpectrum.adicAbv K p).Completion) :=
  (localHaar K r p).map (kpLinearCompletionChart p (u p) (hu p).1 (hu p).2 r)

local instance (p : Global.FinitePlace K) : (kpLinearCompletionHaar u hu r p).IsHaarMeasure :=
  (E p).isHaarMeasure_map (localHaar K r p)

/-- Pull back the tests on the indicated completions. Entries away from `V`
are unused by the restricted product. -/
def kpLinearCompletionTests
    (f : ∀ p : V, SchwartzBruhat (M p.val)) (p : Global.FinitePlace K) :
    SchwartzBruhat (PlaceGroupPoints K GLG (.inr p)) :=
  if h : p ∈ V then Hecke.TestFunction.pullback (E p).toHomeomorph (f ⟨p, h⟩) else 0

/-- Product prescription in matrix coordinates for an arbitrary collection of
irreducible admissible local components. -/
theorem kpLinearRestrictedWeight_completion (g : SmoothCompactKernel K (r + 1))
    (f : ∀ p : V, SchwartzBruhat (M p.val)) (d : KPLinearIndex K r → ℝ) (t : ℝ)
    {s : Langlands.Unramified.SpectralSystem (Global.FinitePlace K) (r + 1)}
    (hs : CuspidalOperatorRealization.IsoClass.HasSpectralSystem.{0, 0} S.val.isoClass s)
    (hV : s.exceptional ⊆ V) (W : V → Type) [∀ p, AddCommGroup (W p)] [∀ p, Module ℂ (W p)]
    (π : ∀ p : V, Representation ℂ (M p.val) (W p)) (hπ : ∀ p, IsAdmissible (π p))
    (hi : ∀ p, (π p).IsIrreducible)
    (h : ∀ p, IsCuspidalRealizationLocalComponent S.val p.val
      ((π p).comp (Matrix.GeneralLinearGroup.map (u p.val).toRingHom))) :
    kpLinearRestrictedWeight V g (kpLinearCompletionTests u hu V f) d t (kpLinearClass S) =
      (if d S = t then ∏ p : V, Character.distribution (kpLinearCompletionHaar u hu r p.val)
        (π p) (hπ p) (f p) else 0) * operatorTrace (kpLinearInfiniteOperator S g) := by
  rw [kpLinearRestrictedWeight_apply V g _ d t S hs hV, ← Finset.prod_attach V]
  congr 2
  apply Finset.prod_congr rfl
  intro p _
  rw [kpLinearCompletionTests, dite_eq_left p.property]
  exact kpLinearFactors_distribution S p.val (u p.val) (hu p.val).1 (hu p.val).2
    (π p) (hπ p) (hi p) (h p) (f p)

end Completion
end Langlands.KazhdanPatterson
