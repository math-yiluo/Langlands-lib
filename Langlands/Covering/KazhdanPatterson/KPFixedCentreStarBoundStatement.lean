import Langlands.Covering.KazhdanPatterson.KPFixedCentreSourcePowers
import Langlands.Covering.KazhdanPatterson.KPFixedCentreStarGlobal
import Langlands.Covering.KazhdanPatterson.KPFixedCentreIrreducibleMeticGlobalLiftStatement

/-! # A single orthogonality condition for the global lift -/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 4500000
set_option maxRecDepth 8192
namespace Langlands.KazhdanPatterson

open _root_.MeasureTheory Global NumberField IsDedekindDomain Automorphic KTheory
open NormalizedTwoCocycle.Extension (projection)
open GlobalClassFieldTheory.Reciprocity
attribute [local instance] trivialCoefficientAction finitePlaceLocalArtinCompletionValuativeRel
  finitePlaceLocalArtinCompletionIsNonarchimedeanLocalField
open KPTraceCoverData GeneralLinear

/-- For three discrete series places, the first supercuspidal, exclude
orthogonal weak lifts as in `HasStarMultiplicityBound` for the first two.
Allow the use of finite character lifts and matched powers at infinity. -/
def KPFixedCentreStarBoundStatement : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [CompactSpace (AdeleQuotient K)] (n : ℕ) [NeZero n]
    (hζ : (primitiveRoots n K).Nonempty) (r' : ℕ), 0 < r' →
  ∀ (c : ℤ) (C : KPTraceCoverData hζ (r' + 1) c),
  letI := C.topology
  ∀ (e : ∀ v : HeightOneSpectrum (𝓞 K),
      FiniteCompletion K v ≃+* (HeightOneSpectrum.adicAbv K v).Completion),
    (∀ v, Continuous (e v) ∧ Continuous (e v).symm) →
    (∀ v (x : K), e v (algebraMap K (FiniteCompletion K v) x) =
      algebraMap K (HeightOneSpectrum.adicAbv K v).Completion x) →
  ∀ (ν : Measure (KPAutomorphicQuotient C.datum C.rationalLift))
    (hν : IsKPQuotientRightInvariant C.datum C.rationalLift ν), ν ≠ 0 → IsFiniteMeasure ν →
  ∀ (S : CuspidalOperatorRealization K r') (hs : CuspidalPairPoles.IsTrivialOnSplitCentre S),
    IsCuspidalRealizationSphericalAtInfinity S →
    (∀ v, IsKPIrreducibleMeticLocalComponent n S v (e v)) →
  ∀ (ω : IdeleClassGroup (𝓞 K) K →ₜ* ℂˣ) (Ω : Subgroup.center C.datum.cocycle.Extension →* ℂˣ),
    S.HasCentralCharacter ω → IsKPCompatibleCentralCharacter hζ c C.hc C.ρ C.hJ C.s C.hs
      C.rationalLift C.ε.val ω Ω →
    C.HasFiniteCharacterLifts e S Ω → C.HasMatchedSourcePowers ⟨S,hs⟩ →
  ∀ a b w : HeightOneSpectrum (𝓞 K), b ≠ a → w ≠ a → w ≠ b →
    HasKPSupercuspidalSource a (e a) S → HasKPAuxiliaryDiscreteSeries a (e a) S →
    HasKPAuxiliaryDiscreteSeries b (e b) S → HasKPAuxiliaryDiscreteSeries w (e w) S →
    C.HasStarMultiplicityBound hν e S Ω a b

namespace KPTraceCoverData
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
open Filter
local notation "Lift" => fun w => IsKPFinitePlaceGlobalLift hζ w c C.hc C.ρ C.hJ C.s C.hs
  C.ε.val C.ε.property e
local notation "Tw" => fun v => kpFinitePlaceTwistedCocycle hζ v c C.hc C.ρ
local notation "W" => fun v => NormalizedTwoCocycle.Extension ((Tw) v)

variable [H : IsFiniteMeasure δ]
include he heK hR hs hmet hr hne hχ hΩ

/-- The same orbital product family admits either choice of auxiliary
place. Apply the bound twice with their order reversed. -/
theorem full_in_expansion_of_starBoundStatement
    (hm : KPFixedCentreStarBoundStatement) (hpw : C.HasMatchedSourcePowers ⟨R,hR⟩)
    (a b w : P) (hab : b ≠ a) (haw : w ≠ a) (hw : w ≠ b)
    (hc : HasKPSupercuspidalSource a (e a) R)
    (ha : HasKPAuxiliaryDiscreteSeries a (e a) R) (hb : HasKPAuxiliaryDiscreteSeries b (e b) R)
    (hd : HasKPAuxiliaryDiscreteSeries w (e w) R)
    (hl : C.HasFiniteCharacterLifts e R Ω)
    (X : Set (Submodule ℂ (Lp ℂ 2 δ))) (hX : IsKPSectorExpansion hδ C.ε.val Ω X) :
    ∃ i : X, ∀ v, (Lift) v δ hδ R i.val := by
  have hbound := hm K n hζ r hr c C e he heK δ hδ hne H R hR hs hmet χ Ω hχ hΩ hl hpw
  have mb := hbound a b w hab haw hw hc ha hb hd
  have mw := hbound a w b haw hab (Ne.symm hw) hc ha hd hb
  choose S E gE mE V gV mV ρ π₀ ht using hl
  obtain ⟨U,_,_,π,h⟩ := C.exists_sectorModels hX S
  let : ∀ v : P, TopologicalSpace ((W) v) := fun v => (S v).topology
  let : ∀ v : P, MeasurableSpace ((W) v) := fun _ => borel _
  have : ∀ v : P, IsTopologicalGroup ((W) v) := fun v => (S v).isTopologicalGroup
  have : ∀ v : P, T2Space ((W) v) := fun v => (S v).t2Space
  have : ∀ v : P, LocallyCompactSpace ((W) v) := fun v => (S v).locallyCompactSpace
  have : ∀ v : P, TotallyDisconnectedSpace ((W) v) := fun v => (S v).totallyDisconnectedSpace
  have : ∀ v : P, BorelSpace ((W) v) := fun _ => ⟨rfl⟩
  let ν : ∀ v : P, Measure ((W) v) := fun _ => Measure.haar
  have : ∀ v, (ν v).IsHaarMeasure := fun v => by unfold ν; infer_instance
  have hπ := fun j v => (h j v).1
  have hρ : ∀ v, IsAdmissible (ρ v) := fun v => (ht v).2.2.2.2.2.choose
  have hp := C.eventually_orbitalProducts_of_powers hδ e he heK R hR hs hpw hmet a b hab hc
    (Nat.succ_le_succ hr) hne hχ hΩ hX S π h ρ π₀ ht ν hπ hρ
  have listed (v : P) (hv : v ≠ a) (hdv : HasKPAuxiliaryDiscreteSeries v (e v) R) :=
    HasSectorOrbitalProducts.listed C e R S ρ π₀ ht hδ π h hX hΩ.2.2.1 a v hv hdv ν hπ hρ hp
  obtain ⟨i,_,hi⟩ := HasListedWeakLifts.full C e R hδ π hX hΩ.2.2.1 hw ha hd mb mw
    (listed b hab hb) (listed w haw hd)
  exact ⟨i,hi⟩

end KPTraceCoverData

/-- Given the finite local theorem and matched powers for real double
covers, the orthogonality condition implies the fixed-centre conclusion. -/
theorem KPFixedCentreStarBoundStatement.globalLift_of_double
    (hm : KPFixedCentreStarBoundStatement) (hl : KPIrreducibleMeticLocalComponentLiftStatement)
    (hp : ∀ (K : Type) [Field K] [NumberField K] [CompactSpace (AdeleQuotient K)]
      (hζ : (primitiveRoots 2 K).Nonempty) (r : ℕ), 0 < r → ¬ IsTotallyComplex K →
      ∀ (c : ℤ) (C : KPTraceCoverData hζ (r+1) c) (S : KPLinearIndex K r),
        IsCuspidalRealizationSphericalAtInfinity S.val → C.HasMatchedSourcePowers S) :
    KPFixedCentreIrreducibleMeticGlobalLiftStatement := by
  intro K _ _ _ n _ hζ r' hr c hc ρ J hJ s hs hcoeff hTor top grp hopen hloc ε hε e he heK
    ν hν hne hfin S hsplit hsph hmet u hu huπ D₀ σ ω Ω hω hΩ
  let C : KPTraceCoverData hζ (r' + 1) c :=
    ⟨hc, ρ, hcoeff, hTor, J, hJ, s, hs, top, grp, hopen, hloc, ⟨ε,hε⟩⟩
  have ht (v : HeightOneSpectrum (𝓞 K)) := IsKPCompatibleCentralCharacter.localTargets
    hζ c hc ρ hJ s hs v hε hΩ hl kpGoodRegularSupport kpCharacterLocalIntegrability
    hr hcoeff hω (hmet v) (he v) (heK v)
  let D := fun v => (C.exists_twistedSplitting v).some
  obtain ⟨F, U, g, m, π, hF, hπ⟩ :=
    C.exists_nearSpectrum e S (u 0) (u 1) Ω D hmet ht hν hfin
  have hpw : C.HasMatchedSourcePowers ⟨S,hsplit⟩ := by
    apply C.hasMatchedSourcePowers_of_double ⟨S,hsplit⟩ hsph
    intro htwo hreal
    subst n
    exact hp K hζ r' hr hreal c C ⟨S,hsplit⟩ hsph
  have hsc : HasKPSupercuspidalSource (u 0) (e (u 0)) S := by
    obtain ⟨A,_,_,τ,hτ,hi,_,hsc⟩ := huπ 0
    exact ⟨A,_,_,τ,hτ,hi,hsc rfl⟩
  have hd (i : Fin 3) : HasKPAuxiliaryDiscreteSeries (u i) (e (u i)) S := by
    obtain ⟨A,_,_,τ,hτ,hi,hsq,_⟩ := huπ i
    exact ⟨A,_,_,τ,hτ,hi,hsq⟩
  have hfl := C.finiteCharacterLifts_of_irreducibleMetic e he heK S hmet hr hω hΩ hl
  have mb := hm K n hζ r' hr c C e he heK ν hν hne hfin S hsplit hsph hmet ω Ω hω hΩ hfl hpw
    (u 0) (u 1) (u 2) (hu.ne (by decide)) (hu.ne (by decide)) (hu.ne (by decide)) hsc (hd 0) (hd 1) (hd 2)
  apply C.uniqueFiniteLift_of_expansion hν e S hΩ.2.2.1 (hd 0) (hd 1) mb hF
  exact C.full_in_expansion_of_starBoundStatement hν e he heK S hsplit hsph hmet hr hne hω hΩ hm hpw
    (u 0) (u 1) (u 2) (hu.ne (by decide)) (hu.ne (by decide)) (hu.ne (by decide)) hsc (hd 0) (hd 1) (hd 2) hfl

/-- Use the archimedean power statement only in degree two. -/
theorem KPFixedCentreStarBoundStatement.globalLift
    (hm : KPFixedCentreStarBoundStatement) (hl : KPIrreducibleMeticLocalComponentLiftStatement)
    (hp : KPTraceArchPowersStatement) : KPFixedCentreIrreducibleMeticGlobalLiftStatement := by
  apply hm.globalLift_of_double hl
  intro K _ _ _ hζ r hr _ c C S hs
  exact C.hasMatchedSourcePowers_of_archPowers hr S hs hp

end Langlands.KazhdanPatterson
