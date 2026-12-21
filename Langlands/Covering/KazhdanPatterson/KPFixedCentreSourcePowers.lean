import Langlands.Covering.KazhdanPatterson.KPFixedCentreOrbitalArch
import Langlands.Covering.KazhdanPatterson.KPTraceComplexMatchedPowers
import Langlands.Covering.KazhdanPatterson.KPTraceDegreeOneMatchedPowers
import Langlands.Covering.KazhdanPatterson.KPTraceArchPowersStatement

/-! # Selecting a nonzero trace among matched archimedean powers -/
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
open private liftHaarForProducts from Langlands.Covering.KazhdanPatterson.KPFixedCentreCuspArch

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
open ArchimedeanGL

/-- The archimedean power property at a single linear index and cover. -/
def HasMatchedSourcePowers (S : KPLinearIndex K r) : Prop :=
  letI := C.topology
  letI := C.group
  ∀ (χ : IdeleClassGroup (𝓞 K) K →ₜ* ℂˣ) (Ω : Z →* ℂˣ),
    S.val.HasCentralCharacter χ →
    IsKPCompatibleCentralCharacter hζ c C.hc C.ρ C.hJ C.s C.hs C.rationalLift C.ε.val χ Ω →
  ∀ (ξ : ∀ w, Subgroup.center ((L) w) →* ℂˣ) (η : ∀ w, Subgroup.center (B w) →* ℂˣ),
    C.PlaceCharacters χ Ω ξ η →
  ∀ [∀ w, MeasurableSpace (Subgroup.center ((L) w))] [∀ w, BorelSpace (Subgroup.center ((L) w))]
    [∀ w, MeasurableSpace (Subgroup.center (B w))] [∀ w, BorelSpace (Subgroup.center (B w))]
    (m : ∀ w, Measure (Subgroup.center ((L) w))) (p : ∀ w, Measure (Subgroup.center (B w)))
    [∀ w, (m w).IsHaarMeasure] [∀ w, (p w).IsHaarMeasure]
    [Fintype ↥(kpArchimedeanPlaces K)] [∀ w, MeasurableSpace (B w)] [∀ w, BorelSpace (B w)]
    [MeasurableSpace (∀ i : ↥(kpArchimedeanPlaces K), B i.val)]
    [BorelSpace (∀ i : ↥(kpArchimedeanPlaces K), B i.val)],
  ∃ (μ : ∀ w, Measure (B w)) (β : Measure (∀ i : ↥(kpArchimedeanPlaces K), B i.val))
    (g : ℕ → SmoothCompactKernel K (r+1)) (f : ℕ → ∀ w, (L) w → ℂ) (U : ℕ → ∀ w, B w → ℂ) (a b : ℝ),
    (∀ w, (μ w).IsHaarMeasure) ∧ β.IsHaarMeasure ∧ C.MatchedPowers S β m p ξ η μ g f U a b

/-- Specialize the general archimedean power assertion. -/
theorem hasMatchedSourcePowers_of_archPowers (hr : 0 < r) (S : KPLinearIndex K r)
    (hs : IsCuspidalRealizationSphericalAtInfinity S.val) (h : KPTraceArchPowersStatement) :
    C.HasMatchedSourcePowers S := h K n hζ r hr c C S hs

/-- The only remaining archimedean case is degree two with a real place. -/
theorem hasMatchedSourcePowers_of_double (S : KPLinearIndex K r)
    (hs : IsCuspidalRealizationSphericalAtInfinity S.val)
    (hd : n = 2 → ¬ IsTotallyComplex K → C.HasMatchedSourcePowers S) :
    C.HasMatchedSourcePowers S := by
  by_cases ht : IsTotallyComplex K
  · exact C.exists_complexMatchedPowers S hs
  by_cases hn : n = 1
  · subst n
    exact C.exists_degreeOneMatchedPowers S
  have hle : n ≤ 2 := le_of_not_gt fun h => ht (nrRealPlaces_eq_zero_iff.mp
    (InfinitePlace.IsPrimitiveRoot.nrRealPlaces_eq_zero_of_two_lt h
      ((mem_primitiveRoots (NeZero.pos n)).mp hζ.choose_spec)))
  have hn₀ := NeZero.ne n
  exact hd (by omega) ht

local notation "hσ" => WeilHilbertSymbol.kpNumberFieldAdelicProjection_rationalLift hζ c C.hc C.ρ
  C.hJ C.s C.hs C.hcoeff C.hTor

/-- The third index of the matched powers gives orbital products over any
number field for which the archimedean power property is known. -/
theorem eventually_orbitalProducts_of_powers [IsFiniteMeasure δ]
    (e : ∀ v : HeightOneSpectrum (𝓞 K),
      FiniteCompletion K v ≃+* (HeightOneSpectrum.adicAbv K v).Completion)
    (he : ∀ v, Continuous (e v) ∧ Continuous (e v).symm)
    (heK : ∀ v (x : K), e v (algebraMap K (FiniteCompletion K v) x) =
      algebraMap K (HeightOneSpectrum.adicAbv K v).Completion x)
    (R : CuspidalOperatorRealization K r) (hR : CuspidalPairPoles.IsTrivialOnSplitCentre R)
    (hs : IsCuspidalRealizationSphericalAtInfinity R)
    (hpow : C.HasMatchedSourcePowers ⟨R,hR⟩)
    (hloc : ∀ v, IsKPIrreducibleMeticLocalComponent n R v (e v))
    (i j₀ : P) (hne : j₀ ≠ i) (hi : HasKPSupercuspidalSource i (e i) R)
    (hr : 2 ≤ r+1) (hn : δ ≠ 0)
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
      C.HasSectorOrbitalProducts hδ e R i S ρ π ν hπ hρ := by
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
  obtain ⟨m,p,b,t,hm₀,hp,hb₀,_,hreal⟩ := C.exists_placeTensor α σ₀ τ
  have hpos := centralIdeleCharacter_positive_of_splitCentre hχ hR
  obtain ⟨ψ,ξ,η,hpl,hψ⟩ := hreal χ Ω hΩ hpos
  let : Fintype ↥(kpArchimedeanPlaces K) := (Set.finite_range Sum.inr).fintype
  let : MeasurableSpace (∀ i : ↥(kpArchimedeanPlaces K), B i.val) := borel _
  have : BorelSpace (∀ i : ↥(kpArchimedeanPlaces K), B i.val) := ⟨rfl⟩
  obtain ⟨μᵥ,β,g,f,u,s,l,hμ,hβ,hm⟩ := hpow χ Ω hχ hΩ ξ η hpl m p
  obtain ⟨rfl,rfl⟩ := PlaceCharacters.restrictions hpl hpos
  have hψ' : C.RealizesRestrictedTensor α σ₀ τ m p b t χ Ω ψ := hψ
  obtain ⟨q,_,_,hq,heq⟩ := hm.1.values
  have hnz : (s : ℂ) ≠ 0 := by exact_mod_cast hm.1.1.1.ne'
  obtain ⟨hi₀,hmatch,hsm,hconv,hg₃⟩ := hm.2.2 1
  have ht₃ : HasKPInfiniteSourceTrace (⟨R,hR⟩ : KPLinearIndex K r) (f 3) :=
    ⟨g 3,hg₃,(heq 1).trans_ne (mul_ne_zero hnz hq)⟩
  have hd : C.HasDetectingOrbitalPair ⟨R,hR⟩ χ Ω σ₀ m p (f 3) (u 3) :=
    ⟨hi₀,hmatch,RealizesRestrictedTensor.detectingInfinity C hψ' hb₀ hχ
      (fun v => ⟨(hi₀ v).1,(hi₀ v).2.1⟩) ht₃⟩
  have hdata := HasDetectingOrbitalPair.eventually_data C hd hψ' e he heK hs hloc hχ
  have hπ₀ : ∀ v, IsAdmissible (π₀ v) := fun v => (ht v).2.2.2.2.2.choose_spec.choose
  have hcus := IsFixedCentreTarget.cuspidal C i (ht i) hi
  have hp₀ : C.HasSelectingCuspPair e R i j₀ χ Ω :=
    HasCuspidalTarget.selectingCuspPair C e he heK R hR hχ hΩ i j₀ hne hcus
  filter_upwards [hdata,eventually_ge_atTop ({i} : Finset P)] with Y hY hYi
  have hY' : insert i (Y.erase i) = Y := Finset.insert_erase (hYi (Finset.mem_singleton_self _))
  exact C.exists_orbitalProducts hδ e (fun v => (he v).1) heK R hR kpSphericalOrbitalTransfer hr hg₂
    hn hΩ hX σ₀ τ m p i j₀ hp₀ (Y.erase i) (Finset.notMem_erase _ _) (by rw [hY']; exact hY.1)
    (by rw [hY']; exact hY.2.1) hpos (f 3) (u 3) hd.1 hd.2.1 μᵥ hsm hconv hψ'
    (by rw [hY']; exact hY.2.2) S π h ρ π₀ ht ν hπ hρ hπ₀

end KPTraceCoverData
end Langlands.KazhdanPatterson
