import Langlands.Covering.KazhdanPatterson.KPFixedCentreCuspidalTransfer
import Langlands.Covering.KazhdanPatterson.KPFixedCentreTargets
import Langlands.Covering.KazhdanPatterson.KPGoodRegularSupportProof
import Langlands.Covering.KazhdanPatterson.KPCharacterLocalIntegrabilityProof

/-! # Weak global lifting from finite-place existence in a fixed central character -/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 4500000
set_option maxRecDepth 8192
namespace Langlands.KazhdanPatterson.KPTraceCoverData

open _root_.MeasureTheory Global NumberField IsDedekindDomain Automorphic KTheory
open NormalizedTwoCocycle.Extension (projection)
open GlobalClassFieldTheory.Reciprocity
attribute [local instance] trivialCoefficientAction finitePlaceLocalArtinCompletionValuativeRel
  finitePlaceLocalArtinCompletionIsNonarchimedeanLocalField
variable {K : Type} [Field K] [NumberField K] [CompactSpace (AdeleQuotient K)]
  {n r : ℕ} [NeZero n] {hζ : (primitiveRoots n K).Nonempty} {c : ℤ}
  (C : KPTraceCoverData hζ (r+1) c)
set_option quotPrecheck false
local notation "P" => HeightOneSpectrum (𝓞 K)
local notation "F" => fun v => (HeightOneSpectrum.adicAbv K v).Completion
local notation "T" => fun v => kpFinitePlaceTwistedCocycle hζ v c C.hc C.ρ
local notation "Z" => Subgroup.center C.datum.cocycle.Extension
private local instance (i : KTheory.NumberFieldPlace K) :
    TopologicalSpace (C.datum.localCocycle i).Extension := C.topology i

/-- At each finite place some pair of local models satisfies the character
identity with the prescribed centre. Splittings may be chosen independently. -/
def HasFiniteCharacterLifts (e : ∀ v : P, FiniteCompletion K v ≃+* (F) v)
    (R : CuspidalOperatorRealization K r) (Ω : Z →* ℂˣ) : Prop :=
  ∀ v : P, ∃ (S : LocalSplitData (projection ((T) v)))
    (U : Type) (_ : AddCommGroup U) (_ : Module ℂ U)
    (V : Type) (_ : AddCommGroup V) (_ : Module ℂ V)
    (ρ : Representation ℂ ((T) v).Extension U) (π : Representation ℂ (GeneralLinear (r+1) ((F) v)) V),
    C.IsFixedCentreTarget v e R S Ω ρ π

variable {χ : IdeleClassGroup (𝓞 K) K →ₜ* ℂˣ} {Ω : Subgroup.center C.datum.cocycle.Extension →* ℂˣ}
  {δ : Measure (KPAutomorphicQuotient C.datum C.rationalLift)}
  (hδ : IsKPQuotientRightInvariant C.datum C.rationalLift δ)
  (e : ∀ v : HeightOneSpectrum (𝓞 K), FiniteCompletion K v ≃+* (HeightOneSpectrum.adicAbv K v).Completion)
  (he : ∀ v, Continuous (e v) ∧ Continuous (e v).symm)
  (heK : ∀ v (x : K), e v (algebraMap K (FiniteCompletion K v) x) =
    algebraMap K (HeightOneSpectrum.adicAbv K v).Completion x)
  (R : CuspidalOperatorRealization K r)
  (hR : CuspidalPairPoles.IsTrivialOnSplitCentre R) (hs : IsCuspidalRealizationSphericalAtInfinity R)
  (hmet : ∀ v, IsKPIrreducibleMeticLocalComponent n R v (e v))
  (hr : 0 < r) (hne : δ ≠ 0) (hχ : R.HasCentralCharacter χ)
  (hΩ : IsKPCompatibleCentralCharacter hζ c C.hc C.ρ C.hJ C.s C.hs C.rationalLift C.ε.val χ Ω)

include he heK hmet hr hχ hΩ in
/-- The irreducible metic local existence theorem suffices to choose the
covered models with the full prescribed centre. -/
theorem finiteCharacterLifts_of_irreducibleMetic (hl : KPIrreducibleMeticLocalComponentLiftStatement) :
    C.HasFiniteCharacterLifts e R Ω := by
  intro v
  obtain ⟨V,_,_,π,hπ,_,hi⟩ := hmet v
  obtain ⟨S⟩ := C.exists_twistedSplitting v
  obtain ⟨U,_,_,ρ,hρ⟩ := IsKPCompatibleCentralCharacter.localTargets
    hζ c C.hc C.ρ C.hJ C.s C.hs v C.ε.property hΩ hl kpGoodRegularSupport kpCharacterLocalIntegrability
    hr C.hcoeff hχ (hmet v) (he v) (heK v) V π hπ hi S
  exact ⟨S,U,_,_,V,_,_,ρ,π,hπ,hρ⟩

variable [IsFiniteMeasure δ] (a b : HeightOneSpectrum (𝓞 K)) (hab : b ≠ a)
  (ha : HasKPSupercuspidalSource a (e a) R) (hb : HasKPAuxiliaryDiscreteSeries b (e b) R)

include he heK hR hs hmet hr hne hχ hΩ hab ha hb

/-- A supercuspidal place and a distinct discrete series place suffice for
weak global existence over a totally complex field, given the local lifts. -/
theorem exists_weakLift_of_finiteCharacterLifts [IsTotallyComplex K] (hl : C.HasFiniteCharacterLifts e R Ω) :
    ∃ J, C.IsWeakFixedCentreLift e R hδ Ω J := by
  choose S U gU mU V gV mV ρ π ht using hl
  have hcus := IsFixedCentreTarget.cuspidal C a (ht a) ha
  have horb := HasCuspidalTarget.orbitalCuspWitness C a hcus (he a).2 (heK a) hR hχ hΩ hab
  exact C.exists_weakLift_of_orbitalCusp hδ e he heK R hR hs hmet (Nat.succ_le_succ hr) hne hχ hΩ
    S ρ π ht a b horb hb

/-- When the covering degree exceeds two the root of unity already precludes
real places. The only extra local input here is irreducible metic existence. -/
theorem exists_weakLift_of_irreducibleMetic (hn : 2 < n) (hl : KPIrreducibleMeticLocalComponentLiftStatement) :
    ∃ J, C.IsWeakFixedCentreLift e R hδ Ω J := by
  have : IsTotallyComplex K := nrRealPlaces_eq_zero_iff.mp
    (InfinitePlace.IsPrimitiveRoot.nrRealPlaces_eq_zero_of_two_lt hn
      ((mem_primitiveRoots (NeZero.pos n)).mp hζ.choose_spec))
  exact C.exists_weakLift_of_finiteCharacterLifts hδ e he heK R hR hs hmet hr hne hχ hΩ a b hab ha hb
    (C.finiteCharacterLifts_of_irreducibleMetic e he heK R hmet hr hχ hΩ hl)

end Langlands.KazhdanPatterson.KPTraceCoverData
