import Langlands.Covering.KazhdanPatterson.KPFixedCentreCombinedRay
import Langlands.Covering.KazhdanPatterson.KPFixedCentreIrreducibleMeticGlobalLiftStatement

/-! # A single comparison for the fixed-centre global lift -/
noncomputable section
set_option autoImplicit false
namespace Langlands.KazhdanPatterson

open Jacquet Filter MeasureTheory HarmonicAnalysis Langlands.Global NumberField IsDedekindDomain
open Langlands.GeneralLinear Langlands.Automorphic
open NormalizedTwoCocycle.Extension (projection)
open KTheory GlobalClassFieldTheory.Reciprocity

attribute [local instance] trivialCoefficientAction finitePlaceLocalArtinCompletionValuativeRel
  finitePlaceLocalArtinCompletionIsNonarchimedeanLocalField
  LocalFieldTopology.generalLinear_t2Space LocalFieldTopology.generalLinear_locallyCompactSpace
  LocalFieldTopology.generalLinear_totallyDisconnectedSpace

open scoped Classical

open Langlands.Covering.GenuineAutomorphic

set_option maxHeartbeats 8500000

/-- The combined ray identity and finite local slices for the full near
spectrum, with fixed character and arbitrary choices of its local models. -/
def KPFixedCentreCombinedComparisonStatement : Prop :=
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
  ∀ S : CuspidalOperatorRealization K r', CuspidalPairPoles.IsTrivialOnSplitCentre S →
    IsCuspidalRealizationSphericalAtInfinity S →
    (∀ v, IsKPIrreducibleMeticLocalComponent n S v (e v)) →
  ∀ u : Fin 3 → HeightOneSpectrum (𝓞 K), Function.Injective u →
    (∀ i, ∃ (W : Type) (_ : AddCommGroup W) (_ : Module ℂ W)
      (τ : Representation ℂ
        (GeneralLinear (r' + 1) (HeightOneSpectrum.adicAbv K (u i)).Completion) W),
      IsCuspidalRealizationLocalComponent S (u i)
          (MonoidHom.comp τ (Matrix.GeneralLinearGroup.map (e (u i)).toRingHom)) ∧
        τ.IsIrreducible ∧ JacquetLanglands.IsEssentiallySquareIntegrable τ ∧
        (i = 0 → GeneralLinear.IsSupercuspidal τ)) →
  ∀ (ω : IdeleClassGroup (𝓞 K) K →ₜ* ℂˣ) (Ω : Subgroup.center C.datum.cocycle.Extension →* ℂˣ),
    S.HasCentralCharacter ω → IsKPCompatibleCentralCharacter hζ c C.hc C.ρ C.hJ C.s C.hs
      C.rationalLift C.ε.val ω Ω →
  ∀ (D : ∀ v : HeightOneSpectrum (𝓞 K), LocalSplitData (projection (kpFinitePlaceTwistedCocycle hζ v c C.hc C.ρ))),
  let G := fun v => (kpFinitePlaceTwistedCocycle hζ v c C.hc C.ρ).Extension
  ∀ (F : Set (Submodule ℂ (Lp ℂ 2 ν))) {U : Option F → HeightOneSpectrum (𝓞 K) → Type}
      [∀ i v, AddCommGroup (U i v)] [∀ i v, Module ℂ (U i v)]
      (π : ∀ i v, Representation ℂ (G v) (U i v)),
      C.IsNearSpectrum e S (u 0) (u 1) Ω hν F →
      (∀ (i : Option F) (v : HeightOneSpectrum (𝓞 K)), C.IsNearModel e S (u 0) (u 1) Ω D hν F i v (π i v)) →
    letI : ∀ v, TopologicalSpace (G v) := fun v => (D v).topology
    haveI : ∀ v, IsTopologicalGroup (G v) := fun v => (D v).isTopologicalGroup
    haveI : ∀ v, T2Space (G v) := fun v => (D v).t2Space
    haveI : ∀ v, LocallyCompactSpace (G v) := fun v => (D v).locallyCompactSpace
    haveI : ∀ v, TotallyDisconnectedSpace (G v) := fun v => by
      have := LocalFieldTopology.generalLinear_totallyDisconnectedSpace
        (HeightOneSpectrum.adicAbv K v).Completion (r' + 1)
      exact (D v).totallyDisconnectedSpace
    letI : ∀ v, MeasurableSpace (G v) := fun _ => borel _
    haveI : ∀ v, BorelSpace (G v) := fun _ => ⟨rfl⟩
    ∃ (μ : ∀ v, Measure (G v)) (_ : ∀ v, (μ v).IsHaarMeasure),
      ∀ hp : ∀ i v, IsAdmissible (π i v), C.HasCombinedRayComparison e S (u 0) (u 1) D hν F π μ hp

/-- The irreducible metic local existence theorem and the combined
comparison suffice for the fixed-centre global theorem. -/
theorem KPFixedCentreCombinedComparisonStatement.globalLift
    (h : KPFixedCentreCombinedComparisonStatement) (hl : KPIrreducibleMeticLocalComponentLiftStatement) :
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
  let G := fun v => (kpFinitePlaceTwistedCocycle hζ v c C.hc C.ρ).Extension
  let : ∀ v, TopologicalSpace (G v) := fun v => (D v).topology
  have : ∀ v, IsTopologicalGroup (G v) := fun v => (D v).isTopologicalGroup
  have : ∀ v, T2Space (G v) := fun v => (D v).t2Space
  have : ∀ v, LocallyCompactSpace (G v) := fun v => (D v).locallyCompactSpace
  have : ∀ v, TotallyDisconnectedSpace (G v) := fun v => by
    have := LocalFieldTopology.generalLinear_totallyDisconnectedSpace
      (HeightOneSpectrum.adicAbv K v).Completion (r' + 1)
    exact (D v).totallyDisconnectedSpace
  let : ∀ v, MeasurableSpace (G v) := fun _ => borel _
  have : ∀ v, BorelSpace (G v) := fun _ => ⟨rfl⟩
  obtain ⟨μ, haar, hcomp⟩ := h K n hζ r' hr c C e he heK ν hν hne hfin S hsplit hsph hmet
    u hu huπ ω Ω hω hΩ D F π hF hπ
  have hd (i : Fin 3) : KPTraceCoverData.HasKPAuxiliaryDiscreteSeries (u i) (e (u i)) S := by
    obtain ⟨W, _, _, τ, hcusp, hi, hsq, _⟩ := huπ i
    exact ⟨W, _, _, τ, hcusp, hi, hsq⟩
  have haux : ∀ v ∈ ({u 0, u 1} : Finset _), KPTraceCoverData.HasKPAuxiliaryDiscreteSeries v (e v) S := by
    intro v hv
    simp only [Finset.mem_insert, Finset.mem_singleton] at hv
    rcases hv with rfl | rfl
    · exact hd 0
    · exact hd 1
  exact C.globalLift_of_nearRay e S (u 0) (u 1) Ω hr he D hν F π hF hπ μ fun hp =>
    C.nearRay_of_combined e S (u 0) (u 1) Ω hΩ.2.2.1 haux D hν F π hF hπ μ hp (hcomp hp)

end Langlands.KazhdanPatterson
