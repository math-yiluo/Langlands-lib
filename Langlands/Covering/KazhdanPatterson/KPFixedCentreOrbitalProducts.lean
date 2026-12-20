import Langlands.Covering.KazhdanPatterson.KPFixedCentreOrbitalPower
import Langlands.Covering.KazhdanPatterson.KPFixedCentreSupercuspidalPlace
import Langlands.Covering.KazhdanPatterson.KPFixedCentreRayInsertion
import Langlands.Covering.KazhdanPatterson.KPFixedCentreNormalizedProducts
import Langlands.Covering.KazhdanPatterson.KPFixedCentreRestrictedAverages

/-! # Normalized products of traces away from a fixed supercuspidal pair -/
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
local notation "q" => QuotientGroup.mk' (kpSplitCentreLift D)
local notation "ω" => fun χ => kpTraceLinearCharacter (Nat.succ_pos r) (centralIdeleCharacter K χ).toMonoidHom
open BaseChange JacquetLanglands
attribute [local instance high] BaseChange.leftQuotientMeasurableSpace
attribute [local instance] BaseChange.leftQuotient_borelSpace
local notation "Δ" => adelicDeterminantNormOneRational K (r+1)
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
local notation "H₀" => Lp ℂ 2 (canonicalMeasure K GLG)

private local instance (i : KTheory.NumberFieldPlace K) :
    TopologicalSpace (C.datum.localCocycle i).Extension := C.topology i
private local instance (i : KTheory.NumberFieldPlace K) :
    IsTopologicalGroup (C.datum.localCocycle i).Extension := C.group i
private local instance : TopologicalSpace C.datum.cocycle.Extension := C.datum.adelicTopology
private local instance : IsTopologicalGroup C.datum.cocycle.Extension :=
  C.datum.adelic_isTopologicalGroup C.levels

variable [CompactSpace (AdeleQuotient K)]
  [MeasurableSpace (AdelicGL.determinantNormOne K (r+1))]
  [MeasurableSpace (C.datum.cocycle.Extension ⧸ kpSplitCentreLift C.datum)]
  {χ : IdeleClassGroup (𝓞 K) K →ₜ* ℂˣ} {Ω : Subgroup.center C.datum.cocycle.Extension →* ℂˣ}
variable {δ : Measure (KPAutomorphicQuotient C.datum C.rationalLift)}
  (hδ : IsKPQuotientRightInvariant C.datum C.rationalLift δ)

variable [BorelSpace (C.datum.cocycle.Extension ⧸ kpSplitCentreLift C.datum)]
  [DiscreteTopology (kpSplitCentreRationalSubgroup C.datum C.rationalLift)]
private local instance (S : CuspidalOperatorRealization K r) :
    CompleteSpace (cuspidalRealizationClosure K r S) :=
  (Submodule.isClosed_topologicalClosure _).completeSpace_coe
local notation "χ'" => fun χ => kpTraceLinearRestriction (Nat.succ_ne_zero r) ((ω) χ)
private local instance (w : KTheory.NumberFieldPlace K) :
    MeasurableSpace (GeneralLinear (r+1) (KTheory.placeCompletion K w)) := borel _
private local instance (w : KTheory.NumberFieldPlace K) :
    BorelSpace (GeneralLinear (r+1) (KTheory.placeCompletion K w)) := ⟨rfl⟩
private local instance (v : Global.FinitePlace K) :
    MeasurableSpace (GeneralLinear (r+1) (HeightOneSpectrum.adicAbv K v).Completion) := borel _
private local instance (v : Global.FinitePlace K) :
    BorelSpace (GeneralLinear (r+1) (HeightOneSpectrum.adicAbv K v).Completion) := ⟨rfl⟩
local notation "Compat" => IsKPCompatibleCentralCharacter hζ c C.hc C.ρ C.hJ C.s C.hs C.rationalLift C.ε.val
local notation "G" => fun v : Global.FinitePlace K => GeneralLinear (r+1) (HeightOneSpectrum.adicAbv K v).Completion
local notation "Tw" => fun v => kpFinitePlaceTwistedCocycle hζ v c C.hc C.ρ
local notation "W" => fun v => NormalizedTwoCocycle.Extension ((Tw) v)
attribute [local instance] LocalFieldTopology.generalLinear_t2Space
  LocalFieldTopology.generalLinear_locallyCompactSpace LocalFieldTopology.generalLinear_totallyDisconnectedSpace
variable [∀ w, MeasurableSpace (C.datum.localCocycle w).Extension]
open HarmonicAnalysis HarmonicAnalysis.Distribution
local notation "P" => Global.FinitePlace K

/-- One family of coefficients for all tested products on `Y`. -/
def HasOrbitalProducts (Y : Finset P) (S : ∀ v : P, LocalSplitData (projection ((Tw) v)))
    {I : Type} {U : I → P → Type} [∀ i v, AddCommGroup (U i v)] [∀ i v, Module ℂ (U i v)]
    {E : P → Type} [∀ v, AddCommGroup (E v)] [∀ v, Module ℂ (E v)]
    (ρ : ∀ v, Representation ℂ ((W) v) (E v))
    (π : ∀ i v, Representation ℂ ((W) v) (U i v)) (A : I → Prop) :
    letI : ∀ v : P, TopologicalSpace ((W) v) := fun v => (S v).topology
    letI : ∀ v : P, MeasurableSpace ((W) v) := fun _ => borel _
    ∀ (ν : ∀ v : P, Measure ((W) v)) [∀ v, (ν v).IsHaarMeasure]
      (_ : ∀ i v, IsAdmissible (π i v)) (_ : ∀ v, IsAdmissible (ρ v)), Prop := by
  let : ∀ v : P, TopologicalSpace ((W) v) := fun v => (S v).topology
  let : ∀ v : P, MeasurableSpace ((W) v) := fun _ => borel _
  have : ∀ v : P, IsTopologicalGroup ((W) v) := fun v => (S v).isTopologicalGroup
  have : ∀ v : P, T2Space ((W) v) := fun v => (S v).t2Space
  have : ∀ v : P, LocallyCompactSpace ((W) v) := fun v => (S v).locallyCompactSpace
  have : ∀ v : P, TotallyDisconnectedSpace ((W) v) := fun v => (S v).totallyDisconnectedSpace
  have : ∀ v : P, BorelSpace ((W) v) := fun _ => ⟨rfl⟩
  intro ν hν hπ hρ
  exact ∃ d : I → ℂ, ∀ f : ∀ v : Y, SchwartzBruhat ((W) v.val),
    (∀ v, Function.support (f v) ⊆ kpRegularPowerLocus ((Tw) v.val)) →
    (∃ v, Function.support (f v) ⊆ kpEllipticPowerLocus ((Tw) v.val)) →
    HasKPWeightedTraceProduct ν ρ hρ π hπ A d f

local notation "l₀" => fun w : V => kpTraceLinearTailUnit (r := r+1) w
local notation "u₀" => kpTraceTailUnit D C.ε.val

variable [BorelSpace (AdelicGL.determinantNormOne K (r+1))]
  {X : Set (Submodule ℂ (Lp ℂ 2 δ))}
  {U : X → Global.FinitePlace K → Type} [∀ j v, AddCommGroup (U j v)] [∀ j v, Module ℂ (U j v)]
variable [∀ w, BorelSpace (C.datum.localCocycle w).Extension]
  {dg : Measure (C.datum.cocycle.Extension ⧸ kpSplitCentreLift C.datum)}
  [dg.IsHaarMeasure] [dg.IsMulRightInvariant] [IsFiniteMeasure δ]
  {E E₀ : Global.FinitePlace K → Type} [∀ v, AddCommGroup (E v)] [∀ v, Module ℂ (E v)]
  [∀ v, AddCommGroup (E₀ v)] [∀ v, Module ℂ (E₀ v)]

/-- One place supplies both supercuspidal tests and selects lifts there.
The variable tests need regular power support and one elliptic witness. -/
theorem exists_orbitalProducts (e : ∀ v : HeightOneSpectrum (𝓞 K),
      FiniteCompletion K v ≃+* (HeightOneSpectrum.adicAbv K v).Completion)
    (he : ∀ v, Continuous (e v)) (heK : ∀ v (x : K), e v (algebraMap K (FiniteCompletion K v) x) =
      algebraMap K (HeightOneSpectrum.adicAbv K v).Completion x)
    (R : CuspidalOperatorRealization K r) (hR : CuspidalPairPoles.IsTrivialOnSplitCentre R)
    (ho : KPSphericalOrbitalTransferStatement) (hr : 2 ≤ r+1) (hμ : dg.map projM = μG₀)
    (hn : δ ≠ 0) (hΩ : Compat χ Ω) (hX : IsKPSectorExpansion hδ C.ε.val Ω X)
    (σ₀ : Measure (Subgroup.center H)) [σ₀.IsHaarMeasure]
    (τ : Measure (Subgroup.center M)) [τ.IsHaarMeasure] (m : ∀ w : V, Measure (Subgroup.center ((L) w))) [∀ w, (m w).IsHaarMeasure]
    (p : ∀ w : V, Measure (Subgroup.center (B w))) [∀ w, (p w).IsHaarMeasure]
    (i j₀ : P) (hpair : C.HasSelectingCuspPair e R i j₀ χ Ω)
    (Y : Finset P) (hiY : i ∉ Y) (ha : C.HasTameTargetsOutside e R Ω (insert i Y))
    (hunit : C.HasOutsideUnits (insert i Y) (kpTensorCentralAverages m ((χ') χ) l₀)
      (kpTensorCentralAverages p (kpTraceCoverRestriction D Ω) u₀))
    (hχ : ∀ t : ℝ≥0ˣ, centralIdeleCharacter K χ (PositiveRealIdeles.full K t) = 1)
    (fArch : ∀ w : V, (L) w → ℂ) (uArch : ∀ w : V, B w → ℂ)
    (hinf : ∀ v : NumberField.InfinitePlace K,
      C.LocalTest (.inr v) (fArch (.inr v)) (uArch (.inr v)))
    (hstar : C.MatchesAtInfinity .orbital (kpTensorCentralAverages m ((χ') χ) fArch)
      (kpTensorCentralAverages p (kpTraceCoverRestriction D Ω) uArch))
    (μᵥ : ∀ w : V, Measure (B w)) [∀ w, (μᵥ w).IsHaarMeasure]
    (hsm : kpTraceLinearArchSmooth fArch) (hconv : kpTraceArchConvolution D μᵥ C.ε.val uArch)
    {α : Measure ℝ≥0ˣ} [α.IsHaarMeasure] [α.IsMulRightInvariant]
    {b₀ t₀ : ℂ} {ψ : Subgroup.center M →* ℂˣ}
    (hreal : C.RealizesRestrictedTensor α σ₀ τ m p b₀ t₀ χ Ω ψ)
    (hdet : HasKPSourceDetection R hR ((ω) χ) σ₀ m
      (kpTensorCentralAverages m ((χ') χ) (fun w => match w with
        | .inl v => (l₀) (.inl v)
        | .inr v => fArch (.inr v))) (insert i Y))
    (S : ∀ v : P, LocalSplitData (projection ((Tw) v)))
    (π : ∀ j v, Representation ℂ ((W) v) (U j v))
    (h : ∀ j v, C.IsSectorModel v (S v) Ω hδ j.val (π j v))
    (ρ : ∀ v, Representation ℂ ((W) v) (E v)) (π₀ : ∀ v, Representation ℂ ((G) v) (E₀ v))
    (ht : ∀ v, C.IsFixedCentreTarget v e R (S v) Ω (ρ v) (π₀ v)) :
    letI : ∀ v : P, TopologicalSpace ((W) v) := fun v => (S v).topology
    letI : ∀ v : P, MeasurableSpace ((G) v) := fun _ => borel _
    letI : ∀ v : P, MeasurableSpace ((W) v) := fun _ => borel _
    ∀ (ν : ∀ v : P, Measure ((W) v)) [∀ v, (ν v).IsHaarMeasure]
      (hπ : ∀ j v, IsAdmissible (π j v)) (hρ : ∀ v, IsAdmissible (ρ v)) (_ : ∀ v, IsAdmissible (π₀ v)),
      C.HasOrbitalProducts Y S ρ π (fun j : X => C.LiftsOutside e R hδ Y j.val) ν hπ hρ := by
  let : ∀ v : P, TopologicalSpace ((W) v) := fun v => (S v).topology
  let : ∀ v : P, MeasurableSpace ((G) v) := fun _ => borel _
  let : ∀ v : P, MeasurableSpace ((W) v) := fun _ => borel _
  have : ∀ v : P, IsTopologicalGroup ((W) v) := fun v => (S v).isTopologicalGroup
  have : ∀ v : P, T2Space ((W) v) := fun v => (S v).t2Space
  have : ∀ v : P, LocallyCompactSpace ((W) v) := fun v => (S v).locallyCompactSpace
  have : ∀ v : P, TotallyDisconnectedSpace ((W) v) := fun v => (S v).totallyDisconnectedSpace
  have : ∀ v : P, BorelSpace ((W) v) := fun _ => ⟨rfl⟩
  intro ν hν hπ hρ hπ₀
  let : MeasurableSpace (Subgroup.center ((G) i)) :=
    inferInstanceAs (MeasurableSpace (Subgroup.center ((L) (.inl i))))
  have : BorelSpace (Subgroup.center ((G) i)) :=
    inferInstanceAs (BorelSpace (Subgroup.center ((L) (.inl i))))
  let m₀ : Measure (Subgroup.center ((G) i)) := m (.inl i)
  have : m₀.IsHaarMeasure := inferInstanceAs (m (.inl i)).IsHaarMeasure
  obtain ⟨μi,hμi,l₁,y₁,hsel,hne,hlocal,hy₁,hcust,_⟩ :=
    hpair (π₀ i) (hπ₀ i) (ht i).2.2.2.2.1 (ht i).1 m₀ (p (.inl i))
  obtain ⟨horb,hlin₁,S₁,hcov₁⟩ := hcust rfl
  let μ : ∀ v : P, Measure ((G) v) := Function.update (fun _ => Measure.haar) i μi
  have hmi : μ i = μi := Function.update_self ..
  have hμ₀ : ∀ v, (μ v).IsHaarMeasure := by
    intro v
    by_cases hv : v = i
    · subst v
      rw [hmi]
      exact hμi
    unfold μ
    rw [Function.update_of_ne hv]
    infer_instance
  have hne' : Character.distribution (μ i) (π₀ i) (hπ₀ i) l₁ ≠ 0 := by
    have htrace (ζ : Measure (GeneralLinear (r+1) (HeightOneSpectrum.adicAbv K i).Completion)) [ζ.IsHaarMeasure] (heq : ζ = μi) :
        Character.distribution ζ (π₀ i) (hπ₀ i) l₁ ≠ 0 := by
      subst ζ
      exact hne
    exact htrace (μ i) hmi
  obtain ⟨a,b,hab,hpow⟩ := HasOutsideUnits.exists_orbitalPowerTensor C i hiY hunit l₁ y₁
    hlocal hy₁ horb ho hr hχ hΩ S μ ν
  let F₀ := kpTensorCentralAverages m ((χ') χ) (fun w => match w with
    | .inl v => (l₀) (.inl v)
    | .inr v => fArch (.inr v))
  obtain ⟨_,_,_,_,_,_,h₂,hsc,_,hlc,_,_,_,htm,hkm,hsm₀⟩ := C.tensorTopology (Nat.succ_ne_zero r)
  let := kpTraceNormOneRational_discrete K (r+1)
  let : SecondCountableTopology H := Topology.IsEmbedding.subtypeVal.secondCountableTopology
  let : T2Space H := Topology.IsEmbedding.subtypeVal.t2Space
  obtain ⟨z,hz,hsrc⟩ := HasKPSourceDetection.exists_factor R hR e he heK ((ω) χ) σ₀ m F₀ (insert i Y) μ π₀ hπ₀
    (fun v => (ht v).2.2.2.2.1) (fun v => (ht v).1) hdet
  let uy : ∀ v : P, B (.inl v) → ℂ := Function.update (fun v => u₀ (.inl v)) i y₁
  let F := kpTensorCentralAverages p (kpTraceCoverRestriction D Ω) (fun w => match w with
    | .inl v => uy v
    | .inr v => uArch (.inr v))
  obtain ⟨d,hd⟩ := C.exists_powerSum (dg := dg) hn hΩ τ p F Y S π h μ ν hπ
  let k := (∏ v : Y, a v.val) * (Character.distribution (μ i) (π₀ i) (hπ₀ i) l₁ * z) /
    (∏ v : Y, b v.val)
  have hk : k ≠ 0 := div_ne_zero (mul_ne_zero
    (Finset.prod_ne_zero_iff.mpr fun v _ => (hab v.val).1) (mul_ne_zero hne' hz))
    (Finset.prod_ne_zero_iff.mpr fun v _ => (hab v.val).2)
  refine ⟨fun j => d j * k⁻¹,?_⟩
  intro f hreg hell
  obtain ⟨l,y,hm,hli,hyi,hi,hu,htr⟩ := hpow fArch uArch hinf hstar f hreg hell
  have hlin : kpTraceLinearRegularity l := by
    refine ⟨?_,fun v => (hm.2.1 v).1,i,?_⟩
    · intro v
      rw [(hi v).1]
      exact hsm v
    · unfold kpTraceLinearAt
      rw [hli]
      exact hlin₁
  have hcov : C.CoverRegularity μᵥ y := by
    refine ⟨fun v => (hm.2.1 v).2,?_,i,S₁,?_⟩
    · intro v
      rw [(hi v).2]
      exact hconv v
    · rw [hyi]
      exact hcov₁
  obtain ⟨s,t,A,T,hs,ht',hcut⟩ := RealizesRestrictedTensor.exists_productCuts C hδ (μG := dg)
    hreal μᵥ hlin hcov hm.1 hn
  have hs' : s.μ.IsHaarMeasure := by rw [hs]; infer_instance
  have htμ : t.μ.IsHaarMeasure := by rw [ht']; infer_instance
  obtain ⟨hp,hw,hw',hf,hu',hA,hT,hc⟩ := hcut
  have hh := hm.2.2.2.isolatedTrace C hδ e R (Finset.subset_insert i Y) hm.2.2.1 ho hr hμ
    (hw.symm ▸ hp.1) hf hA hn hΩ.2.1 hΩ.2.2.2.2.1 hΩ.2.2.2.1 hw' hp.2 hu' hT hc hX hR ha
  let w : X → ℂ := fun j => kpDiscreteTraceWeight X T j.val
  have hsel' : C.IsLiftCoefficient e R i Ω
      (kpTensorCentralAverages p (kpTraceCoverRestriction D Ω) y (.inl i)) := by
    dsimp only [kpTensorCentralAverages]
    rw [hyi]
    exact hsel
  have he (j : X) : (if C.LiftsOutside e R hδ (insert i Y) j.val then w j else 0) =
      (if C.LiftsOutside e R hδ Y j.val then w j else 0) := by
    by_cases hj : w j = 0
    · simp [hj]
    have hl := IsLiftCoefficient.lift C e R hh.1 hn hΩ hw' hp.2 j hj (hX.1 _ j.property).1
      (hX.1 _ j.property).2 i (p (.inl i)) (hm.2.1 i).2 (hm.1.2.2.2.2.2.1 (.inl i)) rfl hsel'
    have hiff : C.LiftsOutside e R hδ (insert i Y) j.val ↔ C.LiftsOutside e R hδ Y j.val := by
      constructor
      · rintro hJ ⟨v,hv⟩
        by_cases hvi : v = i
        · subst v
          exact hl
        exact hJ ⟨v,by simp [hvi,hv]⟩
      · exact fun hJ v => hJ ⟨v.val,fun hv => v.property (Finset.mem_insert_of_mem hv)⟩
    simp only [hiff]
  have hfix (v : P) (hv : v ∉ Y) : y (.inl v) = uy v := by
    by_cases hvi : v = i
    · subst v
      have heq : uy i = y₁ := Function.update_self ..
      exact hyi.trans heq.symm
    have heq : uy v = u₀ (.inl v) := Function.update_of_ne hvi ..
    exact (hu v (by simp [hvi,hv])).2.trans heq.symm
  have hsum := (hd l y a b f t w htr
    (fun v hv => congrArg (centerAverage (p (.inl v)) (kpTraceCoverRestriction D Ω (.inl v))) (hfix v hv))
    (fun v => congrArg (centerAverage (p (.inr v)) (kpTraceCoverRestriction D Ω (.inr v))) (hi v).2)
    hw' ht' hp.2 hh.1).2 (Finset.prod_ne_zero_iff.mpr fun v _ => (hab v.val).2)
      (fun j => C.LiftsOutside e R hδ Y j.val) _ (by rw [← funext he]; exact hh.2.2)
  choose l' y' hy using htr
  have hl (v : ↥(insert i Y)) : l (.inl v.val) =
      (kpInsertTest («H» := G) (w := i) (Y := Y) l' l₁ v : (G) v.val → ℂ) := by
    rcases v with ⟨v,hv⟩
    rcases Finset.mem_insert.mp hv with rfl | hv
    · rw [kpInsertTest.at_new]
      exact hli
    · rw [kpInsertTest.at_old («H» := G) hiY l' l₁ ⟨v,hv⟩]
      exact (hy ⟨v,hv⟩).1
  have hval := hsrc (kpInsertTest («H» := G) (w := i) (Y := Y) l' l₁) _ s A (fun v => congrArg (centerAverage (m (.inl v.val))
    ((χ') χ (.inl v.val))) (hl v))
    (fun v hv => congrArg (centerAverage (m (.inl v)) ((χ') χ (.inl v))) (hu v hv).1)
    (fun v => congrArg (centerAverage (m (.inr v)) ((χ') χ (.inr v))) (hi v).1) hw hs hp.1 hf hA
  have heq : (∏ v : Y, Character.distribution (μ v.val) (π₀ v.val) (hπ₀ v.val) (l' v)) =
      ∏ v : Y, a v.val * Character.distribution (ν v.val) (ρ v.val) (hρ v.val) (f v) := by
    refine Finset.prod_congr rfl fun v _ => ?_
    exact (hy v).2.2.2 (ρ v.val) (π₀ v.val) (hρ v.val) (hπ₀ v.val) (ht v.val).2.2
  rw [kpInsertTest.prod («H» := G) hiY l' l₁
    (fun v => Character.distribution (μ v) (π₀ v) (hπ₀ v)), heq, Finset.prod_mul_distrib,
    mul_comm (∏ v : Y, a v.val), mul_assoc, mul_assoc] at hval
  rw [hval, mul_div_assoc] at hsum
  exact HasKPWeightedTraceProduct.of_scaled hk hsum

end KPTraceCoverData
end Langlands.KazhdanPatterson
