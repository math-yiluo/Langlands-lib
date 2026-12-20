import Langlands.Covering.KazhdanPatterson.KPFixedCentreEllipticSector
import Langlands.Covering.KazhdanPatterson.KPFixedCentreDetectingTensor
import Langlands.Covering.KazhdanPatterson.KPFixedCentreWeakLiftOn

/-! # Weak existence from one orbitally matching supercusp pair -/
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
  {χ : IdeleClassGroup (𝓞 K) K →ₜ* ℂˣ} {Ω : Subgroup.center C.datum.cocycle.Extension →* ℂˣ}
variable {δ : Measure (KPAutomorphicQuotient C.datum C.rationalLift)}
  (hδ : IsKPQuotientRightInvariant C.datum C.rationalLift δ)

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
local notation "G" => fun v => GeneralLinear (r+1) (HeightOneSpectrum.adicAbv K v).Completion
local notation "Tw" => fun v => kpFinitePlaceTwistedCocycle hζ v c C.hc C.ρ
local notation "W" => fun v => NormalizedTwoCocycle.Extension ((Tw) v)
attribute [local instance] LocalFieldTopology.generalLinear_t2Space
  LocalFieldTopology.generalLinear_locallyCompactSpace LocalFieldTopology.generalLinear_totallyDisconnectedSpace
open HarmonicAnalysis HarmonicAnalysis.Distribution
local notation "P" => Global.FinitePlace K

local notation "l₀" => fun w : V => kpTraceLinearTailUnit (r := r+1) w
variable {E E₀ : Global.FinitePlace K → Type} [∀ v, AddCommGroup (E v)] [∀ v, Module ℂ (E v)]
  [∀ v, AddCommGroup (E₀ v)] [∀ v, Module ℂ (E₀ v)]

/-- An ordinary irreducible model at `a` admits a detecting pair with
orbital matching and the two supercusp conditions. The elliptic support
condition belongs at a distinct place `b`. -/
def HasOrbitalCuspWitness (a b : P) (e : FiniteCompletion K a ≃+*
    (HeightOneSpectrum.adicAbv K a).Completion) (R : CuspidalOperatorRealization K r)
    (χ : IdeleClassGroup (𝓞 K) K →ₜ* ℂˣ) (Ω : Z →* ℂˣ) : Prop :=
  b ≠ a ∧ ∃ (A : Type) (_ : AddCommGroup A) (_ : Module ℂ A)
    (τ : Representation ℂ ((G) a) A) (ha : IsAdmissible τ),
    IsCuspidalRealizationLocalComponent R a (τ.comp (Matrix.GeneralLinearGroup.map e.toRingHom)) ∧
    τ.IsIrreducible ∧ C.HasDetectingLocalPair a a b χ Ω τ ha

/-- Transport detection along the equivalence with the chosen ordinary model. -/
theorem HasOrbitalCuspWitness.localPair {a b : P} {e : FiniteCompletion K a ≃+*
    (HeightOneSpectrum.adicAbv K a).Completion} {R : CuspidalOperatorRealization K r}
    (h : C.HasOrbitalCuspWitness a b e R χ Ω)
    {A : Type} [AddCommGroup A] [Module ℂ A] (π : Representation ℂ ((G) a) A)
    (hπ : IsAdmissible π) (hi : π.IsIrreducible)
    (hc : IsCuspidalRealizationLocalComponent R a (π.comp (Matrix.GeneralLinearGroup.map e.toRingHom))) :
    C.HasDetectingLocalPair a a b χ Ω π hπ := by
  obtain ⟨_,_,_,_,τ,ha,ht,hi',hp⟩ := h
  obtain ⟨i⟩ := hc.nonempty_equiv e ht hi hi'
  intro _ _ _ _ m p hm hp'
  obtain ⟨μ,hμ,l,y,hn,hy⟩ := hp m p
  refine ⟨μ,hμ,l,y,?_,hy⟩
  rw [Character.distribution_eq_of_equiv μ hπ ha i]
  exact hn

section Detection
variable
  [MeasurableSpace (AdelicGL.determinantNormOne K (r+1))]
  [MeasurableSpace (C.datum.cocycle.Extension ⧸ kpSplitCentreLift C.datum)]
variable [BorelSpace (C.datum.cocycle.Extension ⧸ kpSplitCentreLift C.datum)]
  [DiscreteTopology (kpSplitCentreRationalSubgroup C.datum C.rationalLift)]
private local instance (S : CuspidalOperatorRealization K r) :
    CompleteSpace (cuspidalRealizationClosure K r S) :=
  (Submodule.isClosed_topologicalClosure _).completeSpace_coe
variable [∀ w, MeasurableSpace (C.datum.localCocycle w).Extension]
variable [BorelSpace (AdelicGL.determinantNormOne K (r+1))]
variable [∀ w, BorelSpace (C.datum.localCocycle w).Extension]
  {dg : Measure (C.datum.cocycle.Extension ⧸ kpSplitCentreLift C.datum)}
  [dg.IsHaarMeasure] [dg.IsMulRightInvariant] [IsFiniteMeasure δ]
/-- One nonzero term supplies both the prescribed lifts and the
elliptic character values detected by the averaged factors. -/
theorem IsDetectingTensor.exists_weakLift_elliptic (e : ∀ v : HeightOneSpectrum (𝓞 K),
      FiniteCompletion K v ≃+* (HeightOneSpectrum.adicAbv K v).Completion)
    (he : ∀ v, Continuous (e v)) (heK : ∀ v (x : K), e v (algebraMap K (FiniteCompletion K v) x) =
      algebraMap K (HeightOneSpectrum.adicAbv K v).Completion x)
    (R : CuspidalOperatorRealization K r) (hR : CuspidalPairPoles.IsTrivialOnSplitCentre R)
    (hr : 2 ≤ r+1) (hμ : dg.map projM = μG₀)
    (hn : δ ≠ 0) (hΩ : Compat χ Ω)
    (σ₀ : Measure (Subgroup.center H)) [σ₀.IsHaarMeasure]
    (τ : Measure (Subgroup.center M)) [τ.IsHaarMeasure] (m : ∀ w : V, Measure (Subgroup.center ((L) w))) [∀ w, (m w).IsHaarMeasure]
    (p : ∀ w : V, Measure (Subgroup.center (B w))) [∀ w, (p w).IsHaarMeasure]
    (Y : Finset P) (ha : C.HasTameTargetsOutside e R Ω Y)
    (fArch : ∀ w : V, (L) w → ℂ)
    (μᵥ : ∀ w : V, Measure (B w)) [∀ w, (μᵥ w).IsHaarMeasure]
    {α : Measure ℝ≥0ˣ} [α.IsHaarMeasure] [α.IsMulRightInvariant]
    {b₀ t₀ : ℂ} {ψ : Subgroup.center M →* ℂˣ}
    (hreal : C.RealizesRestrictedTensor α σ₀ τ m p b₀ t₀ χ Ω ψ)
    (hdet : HasKPSourceDetection R hR ((ω) χ) σ₀ m
      (kpTensorCentralAverages m ((χ') χ) (fun w => match w with
        | .inl v => (l₀) (.inl v)
        | .inr v => fArch (.inr v))) Y)
    (a : P) (π : ∀ v, Representation ℂ ((G) v) (E v)) (hπ : ∀ v, IsAdmissible (π v))
    (hi : ∀ v, (π v).IsIrreducible) (hc : ∀ v, IsCuspidalRealizationLocalComponent R v
      ((π v).comp (Matrix.GeneralLinearGroup.map (e v).toRingHom)))
    {f : ∀ w : V, (L) w → ℂ} {u : ∀ w : V, B w → ℂ}
    (ht : C.IsDetectingTensor m p χ Ω Y a μᵥ π hπ f u) (hinf : ∀ v, f (.inr v) = fArch (.inr v))
    (Y₀ : Finset P) (hsel : ∀ v ∈ Y₀, C.IsLiftCoefficient e R v Ω
      (kpTensorCentralAverages p (kpTraceCoverRestriction D Ω) u (.inl v)))
    (Z₀ : Finset P) (hell : ∀ v ∈ Z₀, C.IsEllipticPowerFactor v Ω
      (kpTensorCentralAverages p (kpTraceCoverRestriction D Ω) u (.inl v))) :
    ∃ J, C.IsWeakFixedCentreLiftOn e R hδ Ω Y₀ J ∧
      ∀ v ∈ Z₀, C.HasEllipticStarComponent v Ω hδ J := by
  obtain ⟨_,htens,hlin,hcov,hout,hmatch,hunit,μ,hμ₀,l,hl⟩ := ht
  obtain ⟨_,_,_,_,_,_,h₂,hsc,_,hlc,_,_,_,htm,hkm,hsm₀⟩ := C.tensorTopology (Nat.succ_ne_zero r)
  let := kpTraceNormOneRational_discrete K (r+1)
  let : SecondCountableTopology H := Topology.IsEmbedding.subtypeVal.secondCountableTopology
  let : T2Space H := Topology.IsEmbedding.subtypeVal.t2Space
  have hF : IsKPDiscreteFamily hδ C.ε.val (fun J => HasKPCentralAction δ hδ Ω J ∧ False) ∅ :=
    ⟨fun _ h => h.elim,Set.pairwise_empty _,fun _ _ h => h.2.elim⟩
  obtain ⟨X,hX,_⟩ := IsKPDiscreteFamily.exists_sectorExpansion («P» := fun _ => False) hF
  obtain ⟨s,t,A,T,hs,ht',hcut⟩ := RealizesRestrictedTensor.exists_productCuts C hδ (μG := dg)
    hreal μᵥ hlin hcov htens hn
  have hs' : s.μ.IsHaarMeasure := by rw [hs]; infer_instance
  have htμ : t.μ.IsHaarMeasure := by rw [ht']; infer_instance
  obtain ⟨hp,hw,hw',hf,hu,hA,hT,htr⟩ := hcut
  obtain ⟨z,hz,hsrc⟩ := HasKPSourceDetection.exists_factor R hR e he heK ((ω) χ) σ₀ m _ Y μ π hπ hi hc hdet
  have hval := hsrc l _ s A (fun v => congrArg (centerAverage (m (.inl v.val))
    ((χ') χ (.inl v.val))) (hl v).1)
    (fun v hv => congrArg (centerAverage (m (.inl v)) ((χ') χ (.inl v))) (hunit v hv))
    (fun v => congrArg (centerAverage (m (.inr v)) ((χ') χ (.inr v))) (hinf v)) hw hs hp.1 hf hA
  have hne := hval.trans_ne (mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun v _ => (hl v).2) hz)
  have hiso := hmatch.isolatedTrace C hδ e R (Finset.erase_subset _ _) hout kpSphericalOrbitalTransfer hr hμ
    (hw.symm ▸ hp.1) hf hA hn hΩ.2.1 hΩ.2.2.2.2.1 hΩ.2.2.2.1 hw' hp.2 hu hT htr hX hR ha
  obtain ⟨J,hJ,hj,hc',hlift,hwt⟩ := C.exists_lift_of_outside_sum e R Ω hδ («V» := Y) (T := T) (d := 1)
    hX (by simpa only [one_mul] using hiso.2.2) hne
  refine ⟨J,⟨⟨hj,hc',LiftsOutside.eventually C e R hδ hlift⟩,fun v hv => ?_⟩,fun v hv => ?_⟩
  · exact IsLiftCoefficient.lift C e R hiso.1 hn hΩ hw' hp.2 ⟨J,hJ⟩ hwt hj hc' v (p (.inl v))
      (hcov.1 v) (htens.2.2.2.2.2.1 (.inl v)) rfl (hsel v hv)
  · exact IsEllipticPowerFactor.starComponent C hiso.1 hn hΩ hw' hp.2 ⟨J,hJ⟩ hwt hj hc' v (hell v hv)

/-- A nonzero term lifts outside the full finite set and at every prescribed
place whose averaged covered factor is a lift coefficient. -/
theorem IsDetectingTensor.exists_weakLift_on (e : ∀ v : HeightOneSpectrum (𝓞 K),
      FiniteCompletion K v ≃+* (HeightOneSpectrum.adicAbv K v).Completion)
    (he : ∀ v, Continuous (e v)) (heK : ∀ v (x : K), e v (algebraMap K (FiniteCompletion K v) x) =
      algebraMap K (HeightOneSpectrum.adicAbv K v).Completion x)
    (R : CuspidalOperatorRealization K r) (hR : CuspidalPairPoles.IsTrivialOnSplitCentre R)
    (hr : 2 ≤ r+1) (hμ : dg.map projM = μG₀)
    (hn : δ ≠ 0) (hΩ : Compat χ Ω)
    (σ₀ : Measure (Subgroup.center H)) [σ₀.IsHaarMeasure]
    (τ : Measure (Subgroup.center M)) [τ.IsHaarMeasure] (m : ∀ w : V, Measure (Subgroup.center ((L) w))) [∀ w, (m w).IsHaarMeasure]
    (p : ∀ w : V, Measure (Subgroup.center (B w))) [∀ w, (p w).IsHaarMeasure]
    (Y : Finset P) (ha : C.HasTameTargetsOutside e R Ω Y)
    (fArch : ∀ w : V, (L) w → ℂ)
    (μᵥ : ∀ w : V, Measure (B w)) [∀ w, (μᵥ w).IsHaarMeasure]
    {α : Measure ℝ≥0ˣ} [α.IsHaarMeasure] [α.IsMulRightInvariant]
    {b₀ t₀ : ℂ} {ψ : Subgroup.center M →* ℂˣ}
    (hreal : C.RealizesRestrictedTensor α σ₀ τ m p b₀ t₀ χ Ω ψ)
    (hdet : HasKPSourceDetection R hR ((ω) χ) σ₀ m
      (kpTensorCentralAverages m ((χ') χ) (fun w => match w with
        | .inl v => (l₀) (.inl v)
        | .inr v => fArch (.inr v))) Y)
    (a : P) (π : ∀ v, Representation ℂ ((G) v) (E v)) (hπ : ∀ v, IsAdmissible (π v))
    (hi : ∀ v, (π v).IsIrreducible) (hc : ∀ v, IsCuspidalRealizationLocalComponent R v
      ((π v).comp (Matrix.GeneralLinearGroup.map (e v).toRingHom)))
    {f : ∀ w : V, (L) w → ℂ} {u : ∀ w : V, B w → ℂ}
    (ht : C.IsDetectingTensor m p χ Ω Y a μᵥ π hπ f u) (hinf : ∀ v, f (.inr v) = fArch (.inr v))
    (Y₀ : Finset P) (hsel : ∀ v ∈ Y₀, C.IsLiftCoefficient e R v Ω
      (kpTensorCentralAverages p (kpTraceCoverRestriction D Ω) u (.inl v))) :
    ∃ J, C.IsWeakFixedCentreLiftOn e R hδ Ω Y₀ J := by
  obtain ⟨J,hJ,_⟩ := IsDetectingTensor.exists_weakLift_elliptic C hδ e he heK R hR hr hμ hn hΩ
    σ₀ τ m p Y ha fArch μᵥ hreal hdet a π hπ hi hc ht hinf Y₀ hsel ∅ (by simp)
  exact ⟨J,hJ⟩

/-- With a detecting tensor, isolate a nonzero summand matching the ordinary
source outside the full finite set. -/
theorem IsDetectingTensor.exists_weakLift (e : ∀ v : HeightOneSpectrum (𝓞 K),
      FiniteCompletion K v ≃+* (HeightOneSpectrum.adicAbv K v).Completion)
    (he : ∀ v, Continuous (e v)) (heK : ∀ v (x : K), e v (algebraMap K (FiniteCompletion K v) x) =
      algebraMap K (HeightOneSpectrum.adicAbv K v).Completion x)
    (R : CuspidalOperatorRealization K r) (hR : CuspidalPairPoles.IsTrivialOnSplitCentre R)
    (hr : 2 ≤ r+1) (hμ : dg.map projM = μG₀)
    (hn : δ ≠ 0) (hΩ : Compat χ Ω)
    (σ₀ : Measure (Subgroup.center H)) [σ₀.IsHaarMeasure]
    (τ : Measure (Subgroup.center M)) [τ.IsHaarMeasure] (m : ∀ w : V, Measure (Subgroup.center ((L) w))) [∀ w, (m w).IsHaarMeasure]
    (p : ∀ w : V, Measure (Subgroup.center (B w))) [∀ w, (p w).IsHaarMeasure]
    (Y : Finset P) (ha : C.HasTameTargetsOutside e R Ω Y)
    (fArch : ∀ w : V, (L) w → ℂ)
    (μᵥ : ∀ w : V, Measure (B w)) [∀ w, (μᵥ w).IsHaarMeasure]
    {α : Measure ℝ≥0ˣ} [α.IsHaarMeasure] [α.IsMulRightInvariant]
    {b₀ t₀ : ℂ} {ψ : Subgroup.center M →* ℂˣ}
    (hreal : C.RealizesRestrictedTensor α σ₀ τ m p b₀ t₀ χ Ω ψ)
    (hdet : HasKPSourceDetection R hR ((ω) χ) σ₀ m
      (kpTensorCentralAverages m ((χ') χ) (fun w => match w with
        | .inl v => (l₀) (.inl v)
        | .inr v => fArch (.inr v))) Y)
    (a : P) (π : ∀ v, Representation ℂ ((G) v) (E v)) (hπ : ∀ v, IsAdmissible (π v))
    (hi : ∀ v, (π v).IsIrreducible) (hc : ∀ v, IsCuspidalRealizationLocalComponent R v
      ((π v).comp (Matrix.GeneralLinearGroup.map (e v).toRingHom)))
    {f : ∀ w : V, (L) w → ℂ} {u : ∀ w : V, B w → ℂ}
    (ht : C.IsDetectingTensor m p χ Ω Y a μᵥ π hπ f u) (hinf : ∀ v, f (.inr v) = fArch (.inr v)) :
    ∃ J, C.IsWeakFixedCentreLift e R hδ Ω J := by
  obtain ⟨J,hJ,_⟩ := IsDetectingTensor.exists_weakLift_on C hδ e he heK R hR hr hμ hn hΩ
    σ₀ τ m p Y ha fArch μᵥ hreal hdet a π hπ hi hc ht hinf ∅ (by simp)
  exact ⟨J,hJ⟩

end Detection

open private liftHaarForProducts from Langlands.Covering.KazhdanPatterson.KPFixedCentreCuspArch

local notation "hσ" => WeilHilbertSymbol.kpNumberFieldAdelicProjection_rationalLift hζ c C.hc C.ρ
  C.hJ C.s C.hs C.hcoeff C.hTor

/-- A weak lift with simultaneous lifting at `Y₀` and nonzero
elliptic character values at `Z₀`, from the corresponding local tests. -/
theorem exists_weakLiftElliptic_of_pairs [IsTotallyComplex K] [IsFiniteMeasure δ]
    (e : ∀ v : HeightOneSpectrum (𝓞 K),
      FiniteCompletion K v ≃+* (HeightOneSpectrum.adicAbv K v).Completion)
    (he : ∀ v, Continuous (e v) ∧ Continuous (e v).symm)
    (heK : ∀ v (x : K), e v (algebraMap K (FiniteCompletion K v) x) =
      algebraMap K (HeightOneSpectrum.adicAbv K v).Completion x)
    (R : CuspidalOperatorRealization K r) (hR : CuspidalPairPoles.IsTrivialOnSplitCentre R)
    (hs : IsCuspidalRealizationSphericalAtInfinity R)
    (hloc : ∀ v, IsKPIrreducibleMeticLocalComponent n R v (e v))
    (hr : 2 ≤ r+1) (hn : δ ≠ 0)
    (hχ : R.HasCentralCharacter χ) (hΩ : Compat χ Ω)
    (π₀ : ∀ v, Representation ℂ ((G) v) (E₀ v)) (hπ₀ : ∀ v, IsAdmissible (π₀ v))
    (hi : ∀ v, (π₀ v).IsIrreducible) (hc : ∀ v, IsCuspidalRealizationLocalComponent R v
      ((π₀ v).comp (Matrix.GeneralLinearGroup.map (e v).toRingHom)))
    (a b : P) (hab : b ≠ a) (Y₀ Z₀ : Finset P)
    (hpair : ∀ v, C.HasDetectingLocalPairWith v a b χ Ω (π₀ v) (hπ₀ v)
      (fun g => (v ∈ Y₀ → C.IsLiftCoefficient e R v Ω g) ∧
        (v ∈ Z₀ → C.IsEllipticPowerFactor v Ω g))) :
    ∃ J, C.IsWeakFixedCentreLiftOn e R hδ Ω Y₀ J ∧
      ∀ v ∈ Z₀, C.HasEllipticStarComponent v Ω hδ J := by
  have := kpSplitCentreRational_discreteTopology D σ hσ C.levels C.proj (Nat.succ_ne_zero r)
  obtain ⟨_,_,_,hb₁,_,hlb,hg,hg',_,hl,_,_,_,htm,hm,hs₀⟩ := C.tensorTopology (Nat.succ_ne_zero r)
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
  obtain ⟨m,p,b₀,t,hm₀,hp,hb₀,_,harch,hreal⟩ := C.exists_archRestrictedTensor α σ₀ τ
  have hpos := centralIdeleCharacter_positive_of_splitCentre hχ hR
  obtain ⟨ψ,hψ⟩ := hreal χ Ω hΩ hpos
  let : MeasurableSpace (GeneralLinear (r+1) ℂ) := borel _
  have : BorelSpace (GeneralLinear (r+1) ℂ) := ⟨rfl⟩
  let μ : Measure (GeneralLinear (r+1) ℂ) := Measure.haar
  obtain ⟨R₀,f,u,hfu,_,hd⟩ := RealizesRestrictedTensor.exists_detectingOrbitalPair C μ
    (S := ⟨R,hR⟩) hψ hb₀ harch hχ hs
  have hconv := hfu.convolution μᵥ
  have hdata := HasDetectingOrbitalPair.eventually_data C hd hψ e he heK hs hloc hχ
  obtain ⟨Y,hY,hsub⟩ := (hdata.and (eventually_ge_atTop (insert a (insert b (Y₀ ∪ Z₀))))).exists
  obtain ⟨l,y,htens,hinf,hsel⟩ := HasOutsideUnits.exists_detectingTensor_with C hY.2.1 hr a b
    (hsub (by simp)) (hsub (by simp)) hab π₀ hπ₀
    (fun v g => (v ∈ Y₀ → C.IsLiftCoefficient e R v Ω g) ∧ (v ∈ Z₀ → C.IsEllipticPowerFactor v Ω g))
    hpair f u hd.1 hd.2.1 μᵥ hfu.linearSmooth hconv
  exact IsDetectingTensor.exists_weakLift_elliptic C hδ e (fun v => (he v).1) heK R hR hr hg₂ hn hΩ
    σ₀ τ m p Y hY.1 f μᵥ hψ hY.2.2 a π₀ hπ₀ hi hc htens hinf Y₀
    (fun v hv => (hsel v (hsub (by simp [hv]))).1 hv) Z₀
    (fun v hv => (hsel v (hsub (by simp [hv]))).2 hv)

/-- Local detecting pairs with lift coefficients on `Y₀` force simultaneous
lifting on `Y₀` in addition to weak lifting. -/
theorem exists_weakLiftOn_of_pairs [IsTotallyComplex K] [IsFiniteMeasure δ]
    (e : ∀ v : HeightOneSpectrum (𝓞 K),
      FiniteCompletion K v ≃+* (HeightOneSpectrum.adicAbv K v).Completion)
    (he : ∀ v, Continuous (e v) ∧ Continuous (e v).symm)
    (heK : ∀ v (x : K), e v (algebraMap K (FiniteCompletion K v) x) =
      algebraMap K (HeightOneSpectrum.adicAbv K v).Completion x)
    (R : CuspidalOperatorRealization K r) (hR : CuspidalPairPoles.IsTrivialOnSplitCentre R)
    (hs : IsCuspidalRealizationSphericalAtInfinity R)
    (hloc : ∀ v, IsKPIrreducibleMeticLocalComponent n R v (e v))
    (hr : 2 ≤ r+1) (hn : δ ≠ 0)
    (hχ : R.HasCentralCharacter χ) (hΩ : Compat χ Ω)
    (π₀ : ∀ v, Representation ℂ ((G) v) (E₀ v)) (hπ₀ : ∀ v, IsAdmissible (π₀ v))
    (hi : ∀ v, (π₀ v).IsIrreducible) (hc : ∀ v, IsCuspidalRealizationLocalComponent R v
      ((π₀ v).comp (Matrix.GeneralLinearGroup.map (e v).toRingHom)))
    (a b : P) (hab : b ≠ a) (Y₀ : Finset P)
    (hpair : ∀ v, C.HasDetectingLocalPairWith v a b χ Ω (π₀ v) (hπ₀ v)
      (fun g => v ∈ Y₀ → C.IsLiftCoefficient e R v Ω g)) :
    ∃ J, C.IsWeakFixedCentreLiftOn e R hδ Ω Y₀ J := by
  have hp (v : P) : C.HasDetectingLocalPairWith v a b χ Ω (π₀ v) (hπ₀ v)
      (fun g => (v ∈ Y₀ → C.IsLiftCoefficient e R v Ω g) ∧
        (v ∈ (∅ : Finset P) → C.IsEllipticPowerFactor v Ω g)) := by
    intro _ _ _ _ m p _ _
    obtain ⟨μ,hμ,l,y,hy,hl⟩ := hpair v m p
    exact ⟨μ,hμ,l,y,⟨hy,fun h => (Finset.notMem_empty _ h).elim⟩,hl⟩
  obtain ⟨J,hJ,_⟩ := C.exists_weakLiftElliptic_of_pairs hδ e he heK R hR hs hloc hr hn hχ hΩ
    π₀ hπ₀ hi hc a b hab Y₀ ∅ hp
  exact ⟨J,hJ⟩

/-- Over a totally complex field a single orbitally matching supercusp pair
and an auxiliary discrete series component suffice for weak existence, given
the local targets with the specified central character. -/
theorem exists_weakLift_of_orbitalCusp [IsTotallyComplex K] [IsFiniteMeasure δ]
    (e : ∀ v : HeightOneSpectrum (𝓞 K),
      FiniteCompletion K v ≃+* (HeightOneSpectrum.adicAbv K v).Completion)
    (he : ∀ v, Continuous (e v) ∧ Continuous (e v).symm)
    (heK : ∀ v (x : K), e v (algebraMap K (FiniteCompletion K v) x) =
      algebraMap K (HeightOneSpectrum.adicAbv K v).Completion x)
    (R : CuspidalOperatorRealization K r) (hR : CuspidalPairPoles.IsTrivialOnSplitCentre R)
    (hs : IsCuspidalRealizationSphericalAtInfinity R)
    (hloc : ∀ v, IsKPIrreducibleMeticLocalComponent n R v (e v))
    (hr : 2 ≤ r+1) (hn : δ ≠ 0)
    (hχ : R.HasCentralCharacter χ) (hΩ : Compat χ Ω)
    (S : ∀ v : P, LocalSplitData (projection ((Tw) v)))
    (ρ : ∀ v, Representation ℂ ((W) v) (E v)) (π₀ : ∀ v, Representation ℂ ((G) v) (E₀ v))
    (ht : ∀ v, C.IsFixedCentreTarget v e R (S v) Ω (ρ v) (π₀ v))
    (a b : P) (ha : C.HasOrbitalCuspWitness a b (e a) R χ Ω)
    (hb : HasKPAuxiliaryDiscreteSeries b (e b) R) :
    ∃ J, C.IsWeakFixedCentreLift e R hδ Ω J := by
  have hpos := centralIdeleCharacter_positive_of_splitCentre hχ hR
  have hπ₀ : ∀ v, IsAdmissible (π₀ v) := fun v => (ht v).2.2.2.2.2.choose_spec.choose
  have hpair (v : P) : C.HasDetectingLocalPair v a b χ Ω (π₀ v) (hπ₀ v) := by
    by_cases hv : v = a
    · subst v
      exact ha.localPair C _ _ (ht a).2.2.2.2.1 (ht a).1
    · exact C.detectingLocalPair_of_ne v e R S ρ π₀ ht a b hv hb hΩ hpos (hπ₀ v)
  obtain ⟨J,hJ,_⟩ := C.exists_weakLiftOn_of_pairs hδ e he heK R hR hs hloc hr hn hχ hΩ
    π₀ hπ₀ (fun v => (ht v).2.2.2.2.1) (fun v => (ht v).1) a b ha.1 ∅
    (fun v => HasDetectingLocalPair.with_condition C v (hpair v) (Q := fun g => v ∈ (∅ : Finset P) → C.IsLiftCoefficient e R v Ω g)
      (fun _ hv => (Finset.notMem_empty _ hv).elim))
  exact ⟨J,hJ⟩

end KPTraceCoverData
end Langlands.KazhdanPatterson
