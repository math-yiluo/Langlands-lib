import Langlands.Covering.KazhdanPatterson.KPFixedCentreWeightedSelection
import Langlands.Covering.KazhdanPatterson.KPFixedCentreSliceDescent
import Langlands.Covering.KazhdanPatterson.KPFixedCentreAuxiliaryFamily
import Langlands.Covering.KazhdanPatterson.KPFixedCentreEllipticSector
import Langlands.Covering.KazhdanPatterson.KPFixedCentreOccurrence

/-! # Detecting local types throughout a fixed central sector -/
set_option Elab.async false
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192
namespace Langlands.KazhdanPatterson.KPTraceCoverData

open _root_.MeasureTheory Global Filter KTheory NumberField IsDedekindDomain
open NormalizedTwoCocycle.Extension (projection)
open HarmonicAnalysis HarmonicAnalysis.Distribution GeneralLinear GlobalClassFieldTheory.Reciprocity Automorphic
open scoped Classical
attribute [local instance] trivialCoefficientAction finitePlaceLocalArtinCompletionValuativeRel
  finitePlaceLocalArtinCompletionIsNonarchimedeanLocalField LocalFieldTopology.generalLinear_t2Space
  LocalFieldTopology.generalLinear_locallyCompactSpace LocalFieldTopology.generalLinear_totallyDisconnectedSpace

variable {K : Type} [Field K] [NumberField K] {n r : ℕ} [NeZero n]
  {hζ : (primitiveRoots n K).Nonempty} {c : ℤ} (C : KPTraceCoverData hζ (r+1) c)
set_option quotPrecheck false
local notation "P" => Global.FinitePlace K
local notation "G" => fun v => GeneralLinear (r+1) (HeightOneSpectrum.adicAbv K v).Completion
local notation "Tw" => fun v => kpFinitePlaceTwistedCocycle hζ v c C.hc C.ρ
local notation "W" => fun v => NormalizedTwoCocycle.Extension ((Tw) v)
private local instance (i : KTheory.NumberFieldPlace K) :
    TopologicalSpace (C.datum.localCocycle i).Extension := C.topology i
private local instance : TopologicalSpace C.datum.cocycle.Extension := C.datum.adelicTopology

variable [CompactSpace (AdeleQuotient K)]
  {χ : IdeleClassGroup (𝓞 K) K →ₜ* ℂˣ} {Ω : Subgroup.center C.datum.cocycle.Extension →* ℂˣ}
  (e : ∀ v : HeightOneSpectrum (𝓞 K),
    FiniteCompletion K v ≃+* (HeightOneSpectrum.adicAbv K v).Completion)
  (R : CuspidalOperatorRealization K r)
  (S : ∀ v : Global.FinitePlace K, LocalSplitData (projection (kpFinitePlaceTwistedCocycle hζ v c C.hc C.ρ)))
  {E E₀ : Global.FinitePlace K → Type} [∀ v, AddCommGroup (E v)] [∀ v, Module ℂ (E v)]
  [∀ v, AddCommGroup (E₀ v)] [∀ v, Module ℂ (E₀ v)]
  (ρ : ∀ v, Representation ℂ (kpFinitePlaceTwistedCocycle hζ v c C.hc C.ρ).Extension (E v))
  (π₀ : ∀ v, Representation ℂ (GeneralLinear (r+1) (HeightOneSpectrum.adicAbv K v).Completion) (E₀ v))
  (ht : ∀ v, C.IsFixedCentreTarget v e R (S v) Ω (ρ v) (π₀ v))
variable {δ : Measure (KPAutomorphicQuotient C.datum C.rationalLift)}
  (hδ : IsKPQuotientRightInvariant C.datum C.rationalLift δ)
  {X : Set (Submodule ℂ (Lp ℂ 2 δ))}
  {U : X → Global.FinitePlace K → Type} [∀ j v, AddCommGroup (U j v)] [∀ j v, Module ℂ (U j v)]
  (π : ∀ j v, Representation ℂ (kpFinitePlaceTwistedCocycle hζ v c C.hc C.ρ).Extension (U j v))
  (h : ∀ j v, C.IsSectorModel v (S v) Ω hδ j.val (π j v))

include ht h in
/-- Regular power tests can exclude finitely many incorrect types among
all models of the sector, without any prior condition on their lifts. -/
theorem sector_type_tests :
    letI : ∀ v : P, TopologicalSpace ((W) v) := fun v => (S v).topology
    letI : ∀ v : P, MeasurableSpace ((W) v) := fun _ => borel _
    haveI : ∀ v : P, IsTopologicalGroup ((W) v) := fun v => (S v).isTopologicalGroup
    haveI : ∀ v : P, T2Space ((W) v) := fun v => (S v).t2Space
    haveI : ∀ v : P, LocallyCompactSpace ((W) v) := fun v => (S v).locallyCompactSpace
    haveI : ∀ v : P, TotallyDisconnectedSpace ((W) v) := fun v => (S v).totallyDisconnectedSpace
    haveI : ∀ v : P, BorelSpace ((W) v) := fun _ => ⟨rfl⟩
    ∀ (ν : ∀ v : P, Measure ((W) v)) [∀ v, (ν v).IsHaarMeasure]
      (hπ : ∀ j v, IsAdmissible (π j v)) (hρ : ∀ v, IsAdmissible (ρ v)),
    HasKPTypeTests ν ρ hρ π hπ (fun v => kpRegularPowerLocus ((Tw) v)) := by
  let : ∀ v : P, TopologicalSpace ((W) v) := fun v => (S v).topology
  let : ∀ v : P, MeasurableSpace ((W) v) := fun _ => borel _
  have : ∀ v : P, IsTopologicalGroup ((W) v) := fun v => (S v).isTopologicalGroup
  have : ∀ v : P, T2Space ((W) v) := fun v => (S v).t2Space
  have : ∀ v : P, LocallyCompactSpace ((W) v) := fun v => (S v).locallyCompactSpace
  have : ∀ v : P, TotallyDisconnectedSpace ((W) v) := fun v => (S v).totallyDisconnectedSpace
  have : ∀ v : P, BorelSpace ((W) v) := fun _ => ⟨rfl⟩
  intro ν hν hπ hρ v L
  let V := kpWithSourceSpace (E v) (fun j => U j v)
  let τ := kpWithSource (ρ v) (fun j => π j v)
  have ha (j : Option X) : IsAdmissible (τ j) := by
    cases j with
    | none => exact hρ v
    | some j => exact hπ j v
  have hi (j : Option X) : (τ j).IsIrreducible := by
    cases j with
    | none => exact (ht v).2.2.1
    | some j => exact (h j v).2.1
  have hp : HasKPSlicedPrescription (ν v) τ ha (kpRegularPowerLocus ((Tw) v))
      (fun j => if Nonempty ((τ j).Equiv (τ none)) then 1 else 0) := by
    apply HasKPSlicedPrescription.indicator_of_interpolation (ν v) τ ha hi none
    intro s f
    have : CharZero (HeightOneSpectrum.adicAbv K v).Completion :=
      charZero_of_injective_algebraMap (algebraMap K _).injective
    obtain ⟨g,hg,he⟩ := @exists_kpFreePowerTest (HeightOneSpectrum.adicAbv K v).Completion _ _ _ _ _ (r+1) n _
      (primitiveRoots_finitePlaceCompletion_nonempty hζ v) (kpFinitePlace_natCast_ne_zero v)
      (kpFinitePlace_rootsOfUnity_pow v) (WeilHilbertSymbol.kpFinitePlaceHilbertPairing hζ v)
      (Or.inr rfl) (Nat.succ_pos r) c (C.hc (.inl v)) (kpFinitePlaceKernelCharacter hζ v C.ρ)
      (WeilHilbertSymbol.kpFinitePlaceKernelCharacter_defect hζ v C.ρ C.hcoeff)
      (S v) (ν v) (hν v) (kpFinitePlaceCoefficientCharacter hζ v C.ε.val C.ε.property)
      (kpFixedCentreRestriction hζ c C.hc C.ρ C.hJ C.s C.hs v Ω) s _ (fun i => V i.val) _ _
      (fun i : s => τ i.val) (fun i => ha i.val) (fun i => hi i.val)
      (by rintro ⟨(_|j), _⟩
          · exact (ht v).2.2.2.1
          · exact (h j v).2.2.2.2.2)
      (by rintro ⟨(_|j), _⟩
          · exact (ht v).2.1
          · exact (h j v).2.2.2.2.1) f
    exact ⟨g,hg,fun i hi => he ⟨i,hi⟩⟩
  obtain ⟨g,hg,he⟩ := hp.2 (insert none (L.image some))
  refine ⟨g,hg,?_,?_⟩
  · have hn : Nonempty ((τ none).Equiv (τ none)) := ⟨.refl _⟩
    change Character.distribution (ν v) (τ none) (ha none) g ≠ 0
    rw [he none ⟨none,Finset.mem_insert_self _ _,hn⟩]
    exact (ite_eq_left hn).trans_ne one_ne_zero
  rintro i ⟨j,hj,hij⟩ hn
  by_contra hne
  apply hn
  change Character.distribution (ν v) (τ (some i)) (ha (some i)) g = 0
  rw [he (some i) ⟨some j,Finset.mem_insert_of_mem (Finset.mem_image_of_mem some hj),hij⟩]
  exact ite_eq_right hne

omit [CompactSpace (AdeleQuotient K)] in
include h in
/-- A nonzero trace on one elliptic power test gives a nonzero normalized
star value for the same sector component. -/
theorem sector_elliptic_value (i : X) (v : P) :
    letI := (S v).topology
    haveI := (S v).isTopologicalGroup
    haveI := (S v).t2Space
    haveI := (S v).locallyCompactSpace
    haveI := (S v).totallyDisconnectedSpace
    letI : MeasurableSpace ((W) v) := borel _
    haveI : BorelSpace ((W) v) := ⟨rfl⟩
    ∀ (ν : Measure ((W) v)) [ν.IsHaarMeasure] (g : SchwartzBruhat ((W) v)),
    Function.support g ⊆ kpEllipticPowerLocus ((Tw) v) →
    Character.distribution ν (π i v) (h i v).1 g ≠ 0 → C.HasEllipticStarComponent v Ω hδ i.val := by
  let := (S v).topology
  have := (S v).isTopologicalGroup
  have := (S v).t2Space
  have := (S v).locallyCompactSpace
  have := (S v).totallyDisconnectedSpace
  let : MeasurableSpace ((W) v) := borel _
  have : BorelSpace ((W) v) := ⟨rfl⟩
  intro ν hν g hg hn
  have : CharZero (HeightOneSpectrum.adicAbv K v).Completion :=
    charZero_of_injective_algebraMap (algebraMap K _).injective
  refine ⟨S v,U i v,_,_,π i v,h i v,?_⟩
  exact @hasKPEllipticStarValue_of_trace (HeightOneSpectrum.adicAbv K v).Completion _ _ _ _ _ (r+1) n _
    (primitiveRoots_finitePlaceCompletion_nonempty hζ v)
    (kpFinitePlace_natCast_ne_zero v) (kpFinitePlace_rootsOfUnity_pow v)
    (WeilHilbertSymbol.kpFinitePlaceHilbertPairing hζ v) (Or.inr rfl) (Nat.succ_pos r) c
    (C.hc (.inl v)) (kpFinitePlaceKernelCharacter hζ v C.ρ)
    (WeilHilbertSymbol.kpFinitePlaceKernelCharacter_defect hζ v C.ρ C.hcoeff)
    (S v) ν hν (kpFinitePlaceCoefficientCharacter hζ v C.ε.val C.ε.property) (U i v) _ _
    (π i v) (h i v).1 (h i v).2.1 (h i v).2.2.2.2.2 g hg hn

include ht h in
/-- Identify agreement with the local target with the lift condition on the
underlying subspace of the central sector. -/
theorem sector_lift_iff_equiv (i : X) (v : P) (hz : HasKPCentralAction δ hδ Ω i.val) :
    IsKPFinitePlaceGlobalLift hζ v c C.hc C.ρ C.hJ C.s C.hs C.ε.val C.ε.property e δ hδ R i.val ↔
      Nonempty ((π i v).Equiv (ρ v)) :=
  C.globalLift_iff_target_equiv v e R (S v) Ω (ρ v) (π₀ v) (ht v) (π i v) hz (h i v).1
    (h i v).2.1 (h i v).2.2.1

/-- Away from `b`, any type of `i` occurring on the local list must lift.
The finite lists can vary over all finite places. -/
def LiftsOnListedTypes (b : P) (L : P → Finset X) (i : X) : Prop :=
  ∀ v, v ≠ b → (∃ j ∈ L v, Nonempty ((π i v).Equiv (π j v))) →
    IsKPFinitePlaceGlobalLift hζ v c C.hc C.ρ C.hJ C.s C.hs C.ε.val C.ε.property e δ hδ R i.val

/-- An index present on every list away from `b` must lift away from `b`. -/
theorem LiftsOnListedTypes.outside {b : P} {L : P → Finset X} {i : X}
    (hl : C.LiftsOnListedTypes e R hδ π b L i) (hi : ∀ v, v ≠ b → i ∈ L v) :
    C.LiftsOutside e R hδ {b} i.val := by
  rintro ⟨v,hv⟩
  have hn : v ≠ b := by simpa only [Finset.mem_singleton] using hv
  exact hl v hn ⟨i,hi v hn,⟨Representation.Equiv.refl _⟩⟩

include ht h in
/-- With lifting already known outside the enlarged set, only the lists
on `Y` have to be tested against the target. -/
theorem liftsOnListedTypes_of_equiv {b : P} {Y : Finset P} (L : P → Finset X) (i : X)
    (hz : HasKPCentralAction δ hδ Ω i.val) (hl : C.LiftsOutside e R hδ (insert b Y) i.val)
    (he : ∀ v : Y, (∃ j ∈ L v.val, Nonempty ((π i v.val).Equiv (π j v.val))) →
      Nonempty ((π i v.val).Equiv (ρ v.val))) :
    C.LiftsOnListedTypes e R hδ π b L i := by
  intro v hv hj
  by_cases hy : v ∈ Y
  · exact (C.sector_lift_iff_equiv e R S ρ π₀ ht hδ π h i v hz).mpr (he ⟨v,hy⟩ hj)
  exact hl ⟨v,by simp [hv,hy]⟩

end Langlands.KazhdanPatterson.KPTraceCoverData
