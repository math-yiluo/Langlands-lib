import Langlands.Covering.KazhdanPatterson.KPFixedCentreCuspProducts
import Langlands.Covering.KazhdanPatterson.KPFixedCentreArchDetection
import Langlands.Covering.KazhdanPatterson.KPTraceLinearUnitary

/-! # Trace products on all sufficiently large sets over totally complex fields -/
set_option Elab.async false
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 7500000
namespace Langlands.KazhdanPatterson

open _root_.MeasureTheory MeasureTheory.Measure Global Filter KTheory NumberField IsDedekindDomain
open NormalizedTwoCocycle.Extension (inl projection)
open scoped Classical
attribute [local instance] trivialCoefficientAction
open HarmonicAnalysis HarmonicAnalysis.Distribution
open scoped NNReal Matrix.Norms.Operator
private theorem liftHaarForProducts {Y Z : Type*} [Group Y] [TopologicalSpace Y] [IsTopologicalGroup Y]
    [LocallyCompactSpace Y] [T2Space Y] [SecondCountableTopology Y] [MeasurableSpace Y] [BorelSpace Y]
    [Group Z] [TopologicalSpace Z] [IsTopologicalGroup Z] [LocallyCompactSpace Z] [T2Space Z]
    [SecondCountableTopology Z] [MeasurableSpace Z] [BorelSpace Z]
    (q : Y →* Z) (hp : IsProperMap q) (hs : Function.Surjective q) (δ : Measure Z)
    [IsHaarMeasure δ] [IsMulRightInvariant δ] :
    ∃ dM : Measure Y, IsHaarMeasure dM ∧ IsMulRightInvariant dM ∧ dM.map q = δ := by
  let m : Measure Y := Measure.haar
  have : IsHaarMeasure (m.map q) := isHaarMeasure_map m q hp.continuous hs
    (isProperMap_iff_tendsto_cocompact.mp hp).2
  let c := haarScalarFactor δ (m.map q)
  have hc : 0 < c := haarScalarFactor_pos_of_isHaarMeasure _ _
  have := IsHaarMeasure.nnreal_smul m hc.ne'
  have hk : IsCompact (q.ker : Set Y) := hp.isCompact_preimage (isCompact_singleton (x := (1 : Z)))
  refine ⟨c • m, this, isMulRightInvariant_of_openMap_compact_ker q hp.continuous
    (q.isOpenMap_of_sigmaCompact hs hp.continuous) hk _ δ,?_⟩
  rw [Measure.map_smul c hp.continuous.measurable.aemeasurable]
  exact (Measure.isMulLeftInvariant_eq_smul δ (m.map q)).symm
namespace KPTraceCoverData
variable {K : Type} [Field K] [NumberField K] {n r : ℕ} [NeZero n]
  {hζ : (primitiveRoots n K).Nonempty} {c : ℤ} (C : KPTraceCoverData hζ (r+1) c)
set_option quotPrecheck false
local notation "V" => KTheory.NumberFieldPlace K
local notation "L" => fun w => GeneralLinear (r+1) (KTheory.placeCompletion K w)
local notation "D" => C.datum
local notation "B" => fun w => NormalizedTwoCocycle.Extension ((D).localCocycle w)
open GeneralLinear GlobalClassFieldTheory.Reciprocity Automorphic
attribute [local instance] finitePlaceLocalArtinCompletionValuativeRel
  finitePlaceLocalArtinCompletionIsNonarchimedeanLocalField
set_option maxRecDepth 8192
local notation "Z" => Subgroup.center (D).cocycle.Extension
open TraceFormula AdelicBlockDeterminantCharacter kpTraceCentreCoordinates
open scoped NNReal
private local instance splitMeasurable : MeasurableSpace ℝ≥0ˣ := borel _
local notation "H" => AdelicGL.determinantNormOne K (r+1)
local notation "M" => (D).cocycle.Extension ⧸ kpSplitCentreLift D
open BaseChange JacquetLanglands
attribute [local instance high] BaseChange.leftQuotientMeasurableSpace
attribute [local instance] BaseChange.leftQuotient_borelSpace
local notation "σ" => C.rationalLift
local notation "Γ" => kpSplitCentreRationalSubgroup D σ
local notation "projM" => kpSplitCentreQuotientProjection D (Nat.succ_ne_zero r)

open _root_.CategoryTheory _root_.AlgebraicGeometry Langlands.Global.AdelicGroupPoints Langlands.GroupScheme
open Langlands.Global.RestrictionSplitCentre Langlands.Analysis Langlands.Analysis.OperatorIdeals
open GroupSchemeFunctions DiscreteHeckeIsolation

private local instance (K : Type) [Field K] (n : ℕ) :
    IsAffine (GroupScheme.GeneralLinear.groupScheme (Fin n) (CommRingCat.of K)).X.left :=
  GroupScheme.GeneralLinear.isAffine_groupScheme (Fin n) (CommRingCat.of K)
private local instance (K : Type) [Field K] (n : ℕ) :
    Smooth (GroupScheme.GeneralLinear.groupScheme (Fin n) (CommRingCat.of K)).X.hom :=
  GroupScheme.GeneralLinear.smoothStatement (Fin n) (CommRingCat.of K)

local notation "GLG" => GroupScheme.GeneralLinear.groupScheme (Fin (r + 1)) (CommRingCat.of K)
private local instance : BorelSpace ℝ≥0ˣ := ⟨rfl⟩
open GeneralLinearGroupPoints
local notation "μG₀" => Measure.map (normOneAdelicHomeomorph K (r+1))
  (Measure.haar : Measure (normOneSubgroup K GLG))

private local instance (i : KTheory.NumberFieldPlace K) :
    TopologicalSpace (C.datum.localCocycle i).Extension := C.topology i
private local instance (i : KTheory.NumberFieldPlace K) :
    IsTopologicalGroup (C.datum.localCocycle i).Extension := C.group i
private local instance : TopologicalSpace C.datum.cocycle.Extension := C.datum.adelicTopology
private local instance : IsTopologicalGroup C.datum.cocycle.Extension :=
  C.datum.adelic_isTopologicalGroup C.levels

variable [CompactSpace (AdeleQuotient K)]
variable {χ : IdeleClassGroup (𝓞 K) K →ₜ* ℂˣ} {Ω : Subgroup.center C.datum.cocycle.Extension →* ℂˣ}
variable {δ : Measure (KPAutomorphicQuotient C.datum C.rationalLift)}
  (hδ : IsKPQuotientRightInvariant C.datum C.rationalLift δ)
private local instance (w : KTheory.NumberFieldPlace K) :
    MeasurableSpace (GeneralLinear (r+1) (KTheory.placeCompletion K w)) := borel _
private local instance (w : KTheory.NumberFieldPlace K) :
    BorelSpace (GeneralLinear (r+1) (KTheory.placeCompletion K w)) := ⟨rfl⟩
private local instance (v : Global.FinitePlace K) :
    MeasurableSpace (GeneralLinear (r+1) (HeightOneSpectrum.adicAbv K v).Completion) := borel _
private local instance (v : Global.FinitePlace K) :
    BorelSpace (GeneralLinear (r+1) (HeightOneSpectrum.adicAbv K v).Completion) := ⟨rfl⟩
local notation "Compat" => IsKPCompatibleCentralCharacter hζ c C.hc C.ρ C.hJ C.s C.hs C.rationalLift C.ε.val
local notation "G" => fun v => GeneralLinear (r+1) (HeightOneSpectrum.adicAbv K v).Completion
local notation "Tw" => fun v => kpFinitePlaceTwistedCocycle hζ v c C.hc C.ρ
local notation "W" => fun v => NormalizedTwoCocycle.Extension ((Tw) v)
attribute [local instance] LocalFieldTopology.generalLinear_t2Space
  LocalFieldTopology.generalLinear_locallyCompactSpace LocalFieldTopology.generalLinear_totallyDisconnectedSpace
open HarmonicAnalysis HarmonicAnalysis.Distribution
local notation "P" => Global.FinitePlace K
variable {X : Set (Submodule ℂ (Lp ℂ 2 δ))}
  {U : X → Global.FinitePlace K → Type} [∀ j v, AddCommGroup (U j v)] [∀ j v, Module ℂ (U j v)]
variable {E E₀ : Global.FinitePlace K → Type} [∀ v, AddCommGroup (E v)] [∀ v, Module ℂ (E v)]
  [∀ v, AddCommGroup (E₀ v)] [∀ v, Module ℂ (E₀ v)]

/-- Products of traces summed over the sector models satisfying the lift
condition away from the selected set, for all sufficiently large sets. -/
def HasSectorCuspProducts (e : ∀ v : HeightOneSpectrum (𝓞 K),
      FiniteCompletion K v ≃+* (HeightOneSpectrum.adicAbv K v).Completion)
    (R : CuspidalOperatorRealization K r) (S : ∀ v : P, LocalSplitData (projection ((Tw) v)))
    (ρ : ∀ v, Representation ℂ ((W) v) (E v)) (π : ∀ j v, Representation ℂ ((W) v) (U j v)) :
    letI : ∀ v : P, TopologicalSpace ((W) v) := fun v => (S v).topology
    letI : ∀ v : P, MeasurableSpace ((W) v) := fun _ => borel _
    ∀ (ν : ∀ v : P, Measure ((W) v)) [∀ v, (ν v).IsHaarMeasure]
      (_ : ∀ j v, IsAdmissible (π j v)) (_ : ∀ v, IsAdmissible (ρ v)), Prop := by
  let : ∀ v : P, TopologicalSpace ((W) v) := fun v => (S v).topology
  let : ∀ v : P, MeasurableSpace ((W) v) := fun _ => borel _
  intro ν hν hπ hρ
  exact ∀ᶠ Y : Finset P in atTop,
    C.HasCuspProducts Y S ρ π (fun j : X => C.LiftsOutside e R hδ Y j.val) ν hπ hρ

local notation "hσ" => WeilHilbertSymbol.kpNumberFieldAdelicProjection_rationalLift hζ c C.hc C.ρ
  C.hJ C.s C.hs C.hcoeff C.hTor

/-- With the spherical orbital transfer statement, a totally complex field
admits a single detecting pair at infinity for all the finite comparisons. -/
theorem eventually_cuspProducts [IsTotallyComplex K] [IsFiniteMeasure δ]
    (e : ∀ v : HeightOneSpectrum (𝓞 K),
      FiniteCompletion K v ≃+* (HeightOneSpectrum.adicAbv K v).Completion)
    (he : ∀ v, Continuous (e v) ∧ Continuous (e v).symm)
    (heK : ∀ v (x : K), e v (algebraMap K (FiniteCompletion K v) x) =
      algebraMap K (HeightOneSpectrum.adicAbv K v).Completion x)
    (R : CuspidalOperatorRealization K r) (hR : CuspidalPairPoles.IsTrivialOnSplitCentre R)
    (hs : IsCuspidalRealizationSphericalAtInfinity R)
    (hloc : ∀ v, IsKPIrreducibleMeticLocalComponent n R v (e v))
    (ho : KPSphericalOrbitalTransferStatement) (hr : 2 ≤ r+1) (hn : δ ≠ 0)
    (hχ : R.HasCentralCharacter χ) (hΩ : Compat χ Ω) (hX : IsKPSectorExpansion hδ C.ε.val Ω X)
    (S : ∀ v : P, LocalSplitData (projection ((Tw) v)))
    (π : ∀ j v, Representation ℂ ((W) v) (U j v))
    (h : ∀ j v, C.IsSectorModel v (S v) Ω hδ j.val (π j v))
    (ρ : ∀ v, Representation ℂ ((W) v) (E v)) (π₀ : ∀ v, Representation ℂ ((G) v) (E₀ v))
    (ht : ∀ v, C.IsFixedCentreTarget v e R (S v) Ω (ρ v) (π₀ v)) :
    letI : ∀ v : P, TopologicalSpace ((W) v) := fun v => (S v).topology
    letI : ∀ v : P, MeasurableSpace ((W) v) := fun _ => borel _
    ∀ (ν : ∀ v : P, Measure ((W) v)) [∀ v, (ν v).IsHaarMeasure]
      (hπ : ∀ j v, IsAdmissible (π j v)) (hρ : ∀ v, IsAdmissible (ρ v)),
      C.HasSectorCuspProducts hδ e R S ρ π ν hπ hρ := by
  let : ∀ v : P, TopologicalSpace ((W) v) := fun v => (S v).topology
  let : ∀ v : P, MeasurableSpace ((W) v) := fun _ => borel _
  intro ν hν hπ hρ
  have := kpSplitCentreRational_discreteTopology D σ hσ C.levels C.proj (Nat.succ_ne_zero r)
  obtain ⟨_,_,_,hb,_,hlb,hg,hg',_,hl,_,_,_,htm,hm,hs₀⟩ := C.tensorTopology (Nat.succ_ne_zero r)
  have hq := kpSplitCentreQuotientProjection_isOpenQuotientMap D C.levels C.proj (Nat.succ_ne_zero r)
  have : SecondCountableTopology H := _root_.Topology.IsOpenQuotientMap.secondCountableTopology hq
  have : T2Space H := Topology.IsEmbedding.subtypeVal.t2Space
  let : MeasurableSpace M := borel _
  have : BorelSpace M := ⟨rfl⟩
  let : MeasurableSpace H := borel _
  have : BorelSpace H := ⟨rfl⟩
  obtain ⟨hδ₀,hδ₁⟩ := kpTraceLinearUnitary.haar (K := K) (r := r)
  obtain ⟨dg,hg₀,hg₁,hg₂⟩ := liftHaarForProducts projM
    (isProperMap_kpSplitCentreQuotientProjection D C.levels C.proj (Nat.succ_ne_zero r)
      (n := n) (fun a => Subtype.ext a.property)) hq.surjective μG₀
  let : ∀ w : V, MeasurableSpace (B w) := fun _ => borel _
  have : ∀ w : V, BorelSpace (B w) := fun _ => ⟨rfl⟩
  let μᵥ : ∀ w : V, Measure (B w) := fun _ => Measure.haar
  have : ∀ w, (μᵥ w).IsHaarMeasure := fun w => by unfold μᵥ; infer_instance
  let α : Measure ℝ≥0ˣ := Measure.haar
  have hZH : IsClosed (Subgroup.center H : Set H) := by
    rw [Subgroup.coe_center, ← Set.centralizer_univ]
    exact Set.isClosed_centralizer _
  have hZM : IsClosed (Subgroup.center M : Set M) := by
    rw [Subgroup.coe_center, ← Set.centralizer_univ]
    exact Set.isClosed_centralizer _
  have : LocallyCompactSpace (Subgroup.center H) := hZH.locallyCompactSpace
  have : LocallyCompactSpace (Subgroup.center M) := hZM.locallyCompactSpace
  let σ₀ : Measure (Subgroup.center H) := Measure.haar
  let τ : Measure (Subgroup.center M) := Measure.haar
  obtain ⟨m,p,b,t,hm₀,hp,hb₀,_,harch,hreal⟩ := C.exists_archRestrictedTensor α σ₀ τ
  have hpos := centralIdeleCharacter_positive_of_splitCentre hχ hR
  obtain ⟨ψ,hψ⟩ := hreal χ Ω hΩ hpos
  let : MeasurableSpace (GeneralLinear (r+1) ℂ) := borel _
  have : BorelSpace (GeneralLinear (r+1) ℂ) := ⟨rfl⟩
  let μ : Measure (GeneralLinear (r+1) ℂ) := Measure.haar
  obtain ⟨R₀,f,u,hfu,_,hd⟩ := RealizesRestrictedTensor.exists_detectingOrbitalPair C μ
    (S := ⟨R,hR⟩) hψ hb₀ harch hχ hs
  have hconv := hfu.convolution μᵥ
  have hdata := HasDetectingOrbitalPair.eventually_data C hd hψ e he heK hs hloc hχ
  have hπ₀ : ∀ v, IsAdmissible (π₀ v) := fun v => (ht v).2.2.2.2.2.choose_spec.choose
  filter_upwards [hdata] with Y hY
  exact C.exists_cuspProducts hδ e (fun v => (he v).1) heK R hR ho hr hg₂ hn hΩ hX σ₀ τ
    m p Y hY.1 hY.2.1 hpos f u hd.1 hd.2.1 μᵥ hfu.linearSmooth hconv hψ hY.2.2 S π h ρ π₀ ht
    ν hπ hρ hπ₀

end KPTraceCoverData
end Langlands.KazhdanPatterson
