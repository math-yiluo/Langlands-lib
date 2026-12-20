import Langlands.Covering.KazhdanPatterson.KPFixedCentreSupercuspidalPlace

/-! # Weak lifting with simultaneous elliptic character values -/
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

/-- A weak lift matching at `a` with nonzero star character at every member
of `Z₀`. Each local model belongs to the same global submodule. -/
def IsWeakLiftWithEllipticValues (Ω : Z →* ℂˣ) (a : P) (Z₀ : Finset P)
    (J : Submodule ℂ (Lp ℂ 2 δ)) : Prop :=
  C.IsWeakFixedCentreLiftOn e R hδ Ω {a} J ∧ ∀ v ∈ Z₀, C.HasEllipticStarComponent v Ω hδ J

variable [IsFiniteMeasure δ]
include he heK hR hs hmet hr hne hχ hΩ

/-- Choose a nonempty set of auxiliary discrete series places away from the
supercuspidal place. A single weak lift has elliptic character at all of them. -/
theorem exists_weakLiftWithEllipticValues [IsTotallyComplex K]
    (a : P) (ha : HasKPSupercuspidalSource a (e a) R)
    (Z₀ : Finset P) (hz : Z₀.Nonempty) (haz : a ∉ Z₀)
    (hell : ∀ v ∈ Z₀, HasKPAuxiliaryDiscreteSeries v (e v) R)
    (hl : C.HasFiniteCharacterLifts e R Ω) :
    ∃ J, C.IsWeakLiftWithEllipticValues hδ e R Ω a Z₀ J := by
  obtain ⟨b,hb⟩ := hz
  have hab : b ≠ a := fun h => haz (h ▸ hb)
  choose S U gU mU V gV mV ρ π ht using hl
  have hcus := IsFixedCentreTarget.cuspidal C a (ht a) ha
  have hp : C.HasSelectingCuspPair e R a b χ Ω :=
    HasCuspidalTarget.selectingCuspPair C e he heK R hR hχ hΩ a b hab hcus
  have hπ : ∀ v, IsAdmissible (π v) := fun v => (ht v).2.2.2.2.2.choose_spec.choose
  have hpair : ∀ v, C.HasDetectingLocalPairWith v a b χ Ω (π v) (hπ v)
      (fun g => (v ∈ ({a} : Finset P) → C.IsLiftCoefficient e R v Ω g) ∧
        (v ∈ Z₀ → C.IsEllipticPowerFactor v Ω g)) := by
    intro v
    by_cases hv : v = a
    · subst v
      intro m p _ _
      obtain ⟨μ,hμ,l,y,hy,hl⟩ := hp (π a) (hπ a) (ht a).2.2.2.2.1 (ht a).1 m p
      exact ⟨μ,hμ,l,y,⟨fun _ => hy,fun h => (haz h).elim⟩,hl⟩
    · have hpos := centralIdeleCharacter_positive_of_splitCentre hχ hR
      have hna : v ∉ ({a} : Finset P) := fun h => hv (Finset.mem_singleton.mp h)
      by_cases hZ : v ∈ Z₀
      · intro m p _ _
        obtain ⟨μ,hμ,l,y,hy,hl⟩ := C.detectingEllipticPair v e R S ρ π ht a b hv (hell v hZ)
          hΩ hpos (hπ v) m p
        exact ⟨μ,hμ,l,y,⟨fun h => (hna h).elim,fun _ => hy⟩,hl⟩
      · exact HasDetectingLocalPair.with_condition C v
          (C.detectingLocalPair_of_ne v e R S ρ π ht a b hv (hell b hb) hΩ hpos (hπ v))
          (Q := fun g => (v ∈ ({a} : Finset P) → C.IsLiftCoefficient e R v Ω g) ∧
            (v ∈ Z₀ → C.IsEllipticPowerFactor v Ω g))
          (fun _ => ⟨fun h => (hna h).elim,fun h => (hZ h).elim⟩)
  exact C.exists_weakLiftElliptic_of_pairs hδ e he heK R hR hs hmet (Nat.succ_le_succ hr) hne hχ hΩ
    π hπ (fun v => (ht v).2.2.2.2.1) (fun v => (ht v).1) a b hab {a} Z₀ hpair

/-- At the three specified places, match at the first and detect elliptic
character at both others. The irreducible metic local theorem is assumed. -/
theorem exists_weakLiftWithEllipticValues_three [IsTotallyComplex K]
    (u : Fin 3 → P) (hu : Function.Injective u)
    (haux : ∀ i, ∃ (A : Type) (_ : AddCommGroup A) (_ : Module ℂ A)
      (τ : Representation ℂ (GeneralLinear (r+1) ((F) (u i))) A),
      IsCuspidalRealizationLocalComponent R (u i)
        (τ.comp (Matrix.GeneralLinearGroup.map (e (u i)).toRingHom)) ∧
      τ.IsIrreducible ∧ JacquetLanglands.IsEssentiallySquareIntegrable τ ∧
      (i = 0 → GeneralLinear.IsSupercuspidal τ))
    (hl : KPIrreducibleMeticLocalComponentLiftStatement) :
    ∃ J, C.IsWeakLiftWithEllipticValues hδ e R Ω (u 0) {u 1, u 2} J := by
  have ha : HasKPSupercuspidalSource (u 0) (e (u 0)) R := by
    obtain ⟨A,_,_,τ,hτ,hi,_,hsc⟩ := haux 0
    exact ⟨A,_,_,τ,hτ,hi,hsc rfl⟩
  have hd (i : Fin 3) : HasKPAuxiliaryDiscreteSeries (u i) (e (u i)) R := by
    obtain ⟨A,_,_,τ,hτ,hi,hsq,_⟩ := haux i
    exact ⟨A,_,_,τ,hτ,hi,hsq⟩
  refine C.exists_weakLiftWithEllipticValues hδ e he heK R hR hs hmet hr hne hχ hΩ (u 0) ha
    {u 1, u 2} ⟨u 1, by simp⟩ ?_ ?_
    (C.finiteCharacterLifts_of_irreducibleMetic e he heK R hmet hr hχ hΩ hl)
  · simp [hu.eq_iff]
  · intro v hv
    simp only [Finset.mem_insert, Finset.mem_singleton] at hv
    rcases hv with rfl | rfl
    · exact hd 1
    · exact hd 2

end Langlands.KazhdanPatterson.KPTraceCoverData
