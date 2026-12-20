import Langlands.Covering.KazhdanPatterson.KPFixedCentreWeakExistence

/-! # Detecting a weak lift at the supercuspidal source place -/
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
local notation "Z" => Subgroup.center C.datum.cocycle.Extension
private local instance (i : KTheory.NumberFieldPlace K) :
    TopologicalSpace (C.datum.localCocycle i).Extension := C.topology i
open HarmonicAnalysis HarmonicAnalysis.Distribution GeneralLinear
open TraceFormula AdelicBlockDeterminantCharacter kpTraceCentreCoordinates
open scoped Classical
attribute [local instance] LocalFieldTopology.generalLinear_t2Space
  LocalFieldTopology.generalLinear_locallyCompactSpace LocalFieldTopology.generalLinear_totallyDisconnectedSpace
private local instance (v : P) : MeasurableSpace (GeneralLinear (r+1) ((F) v)) := borel _
private local instance (v : P) : BorelSpace (GeneralLinear (r+1) ((F) v)) := ⟨rfl⟩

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

/-- A detecting pair at `a` whose covered average selects a fixed-centre
lift. Detection is required for each irreducible ordinary component model. -/
def HasSelectingCuspPair (a b : P) (χ : IdeleClassGroup (𝓞 K) K →ₜ* ℂˣ) (Ω : Z →* ℂˣ) : Prop :=
  ∀ {A : Type} [AddCommGroup A] [Module ℂ A]
    (π : Representation ℂ (GeneralLinear (r+1) ((F) a)) A) (hπ : IsAdmissible π),
    π.IsIrreducible →
    IsCuspidalRealizationLocalComponent R a (π.comp (Matrix.GeneralLinearGroup.map (e a).toRingHom)) →
    C.HasDetectingLocalPairWith a a b χ Ω π hπ (C.IsLiftCoefficient e R a Ω)

variable [IsFiniteMeasure δ] (a b : HeightOneSpectrum (𝓞 K)) (hab : b ≠ a)
  (ha : HasKPSupercuspidalSource a (e a) R) (hb : HasKPAuxiliaryDiscreteSeries b (e b) R)

include he heK hR hχ hΩ hab in
/-- The two local cuspidality conditions give a selecting pair. -/
theorem HasCuspidalTarget.selectingCuspPair (ht : C.HasCuspidalTarget a (e a) R Ω) :
    C.HasSelectingCuspPair e R a b χ Ω := by
  obtain ⟨A,_,_,τ,U,_,_,ρ,S,hτ,hL,hsc,hqc⟩ := ht
  have hp : C.HasDetectingLocalPairWith a a b χ Ω τ hsc.1 (C.IsLiftCoefficient e R a Ω) :=
    C.detectingLocalPairWith_of_cuspidal a (e := e a) (π := τ) (S := S) (ρ := ρ)
      hτ hL hsc hqc (he a).2 (heK a) hR hχ hΩ hab (Q := C.IsLiftCoefficient e R a Ω)
      (fun _ hu => ⟨U,A,_,_,_,_,ρ,τ,S,⟨hτ,hL⟩,hu⟩)
  intro V _ _ π hπ hi hc
  obtain ⟨i⟩ := hc.nonempty_equiv (e a) hτ hi hL.2.2.2.1
  intro _ _ _ _ m p _ _
  obtain ⟨μ,hμ,l,y,hy,hn,hl⟩ := hp m p
  refine ⟨μ,hμ,l,y,hy,?_,hl⟩
  rw [Character.distribution_eq_of_equiv μ hπ hsc.1 i]
  exact hn

include he heK hR hs hmet hr hne hχ hΩ hab ha hb

/-- A single weak lift matches also at the designated supercuspidal place. -/
theorem exists_weakLiftAtCusp_of_finiteCharacterLifts [IsTotallyComplex K]
    (hl : C.HasFiniteCharacterLifts e R Ω) :
    ∃ J, C.IsWeakFixedCentreLiftOn e R hδ Ω {a} J := by
  choose S U gU mU V gV mV ρ π ht using hl
  have hcus := IsFixedCentreTarget.cuspidal C a (ht a) ha
  have hp : C.HasSelectingCuspPair e R a b χ Ω :=
    HasCuspidalTarget.selectingCuspPair C e he heK R hR hχ hΩ a b hab hcus
  have hπ : ∀ v, IsAdmissible (π v) := fun v => (ht v).2.2.2.2.2.choose_spec.choose
  have hpair : ∀ v, C.HasDetectingLocalPairWith v a b χ Ω (π v) (hπ v)
      (fun g => v ∈ ({a} : Finset P) → C.IsLiftCoefficient e R v Ω g) := by
    intro v
    by_cases hv : v = a
    · subst v
      intro m p _ _
      obtain ⟨μ,hμ,l,y,hy,hl⟩ := hp (π a) (hπ a) (ht a).2.2.2.2.1 (ht a).1 m p
      exact ⟨μ,hμ,l,y,fun _ => hy,hl⟩
    · have hpos := centralIdeleCharacter_positive_of_splitCentre hχ hR
      exact HasDetectingLocalPair.with_condition C v
        (C.detectingLocalPair_of_ne v e R S ρ π ht a b hv hb hΩ hpos (hπ v))
        (Q := fun g => v ∈ ({a} : Finset P) → C.IsLiftCoefficient e R v Ω g)
        (fun _ h => (hv (Finset.mem_singleton.mp h)).elim)
  exact C.exists_weakLiftOn_of_pairs hδ e he heK R hR hs hmet (Nat.succ_le_succ hr) hne hχ hΩ
    π hπ (fun v => (ht v).2.2.2.2.1) (fun v => (ht v).1) a b hab {a} hpair

/-- With covering degree greater than two the root of unity suffices for
total complexity. The local existence input is the irreducible metic theorem. -/
theorem exists_weakLiftAtCusp_of_irreducibleMetic (hn : 2 < n)
    (hl : KPIrreducibleMeticLocalComponentLiftStatement) :
    ∃ J, C.IsWeakFixedCentreLiftOn e R hδ Ω {a} J := by
  have : IsTotallyComplex K := nrRealPlaces_eq_zero_iff.mp
    (InfinitePlace.IsPrimitiveRoot.nrRealPlaces_eq_zero_of_two_lt hn
      ((mem_primitiveRoots (NeZero.pos n)).mp hζ.choose_spec))
  exact C.exists_weakLiftAtCusp_of_finiteCharacterLifts hδ e he heK R hR hs hmet hr hne hχ hΩ a b hab ha hb
    (C.finiteCharacterLifts_of_irreducibleMetic e he heK R hmet hr hχ hΩ hl)

end Langlands.KazhdanPatterson.KPTraceCoverData
