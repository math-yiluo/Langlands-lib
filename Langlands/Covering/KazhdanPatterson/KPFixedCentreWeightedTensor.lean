import Langlands.Covering.KazhdanPatterson.KPFixedCentreWeightedComparison

/-! # Weighted trace products for regular power tests with an elliptic place -/
set_option Elab.async false
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 7500000
namespace Langlands.KazhdanPatterson

open _root_.MeasureTheory MeasureTheory.Measure Global Filter KTheory NumberField IsDedekindDomain
open NormalizedTwoCocycle.Extension (inl projection)
open scoped Classical
attribute [local instance] trivialCoefficientAction
namespace KPTraceCoverData
variable (matchKind : InfiniteMatchKind)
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
local notation "G" => fun v => GeneralLinear (r+1) (HeightOneSpectrum.adicAbv K v).Completion
local notation "Tw" => fun v => kpFinitePlaceTwistedCocycle hζ v c C.hc C.ρ
local notation "W" => fun v => NormalizedTwoCocycle.Extension ((Tw) v)
attribute [local instance] LocalFieldTopology.generalLinear_t2Space
  LocalFieldTopology.generalLinear_locallyCompactSpace LocalFieldTopology.generalLinear_totallyDisconnectedSpace
variable [∀ w, MeasurableSpace (C.datum.localCocycle w).Extension]
open HarmonicAnalysis HarmonicAnalysis.Distribution
local notation "P" => Global.FinitePlace K

local notation "l₀" => fun w : V => kpTraceLinearTailUnit (r := r+1) w
local notation "u₀" => kpTraceTailUnit D C.ε.val

/-- A single choice of multipliers and weights works for all the indicated
power tests. The cut hypothesis concerns the actual matching pair. -/
def HasWeightedTensor (e : ∀ v : HeightOneSpectrum (𝓞 K),
      FiniteCompletion K v ≃+* (HeightOneSpectrum.adicAbv K v).Completion)
    (R : CuspidalOperatorRealization K r) (hR : CuspidalPairPoles.IsTrivialOnSplitCentre R)
    (X : Set (Submodule ℂ (Lp ℂ 2 δ))) (dg : Measure M) [dg.IsHaarMeasure] [dg.IsMulRightInvariant]
    (σ₀ : Measure (Subgroup.center H)) (τ : Measure (Subgroup.center M)) (χ : IdeleClassGroup (𝓞 K) K →ₜ* ℂˣ)
    (Ω : Z →* ℂˣ) (m : ∀ w : V, Measure (Subgroup.center ((L) w)))
    (p : ∀ w, Measure (Subgroup.center (B w))) (fArch : ∀ w, (L) w → ℂ) (uArch : ∀ w, B w → ℂ)
    (Y : Finset P) (S : ∀ v : P, LocalSplitData (projection ((Tw) v)))
    {U : X → P → Type} [∀ j v, AddCommGroup (U j v)] [∀ j v, Module ℂ (U j v)]
    {E : P → Type} [∀ v, AddCommGroup (E v)] [∀ v, Module ℂ (E v)]
    (ρ : ∀ v, Representation ℂ ((W) v) (E v))
    (π : ∀ j v, Representation ℂ ((W) v) (U j v)) :
    letI : ∀ v : P, TopologicalSpace ((W) v) := fun v => (S v).topology
    letI : ∀ v : P, MeasurableSpace ((G) v) := fun _ => borel _
    letI : ∀ v : P, MeasurableSpace ((W) v) := fun _ => borel _
    ∀ (μ : ∀ v : P, Measure ((G) v)) (ν : ∀ v : P, Measure ((W) v))
      [∀ v, (μ v).IsHaarMeasure] [∀ v, (ν v).IsHaarMeasure] (_ : ∀ j v, IsAdmissible (π j v))
      (_ : ∀ v, IsAdmissible (ρ v)) (_ _ : P → ℂ) (_ : ℂ) (_ : X → ℂ)
      (_ : optParam InfiniteMatchKind .pointwise), Prop := by
  let : ∀ v : P, TopologicalSpace ((W) v) := fun v => (S v).topology
  let : ∀ v : P, MeasurableSpace ((G) v) := fun _ => borel _
  let : ∀ v : P, MeasurableSpace ((W) v) := fun _ => borel _
  have : ∀ v : P, IsTopologicalGroup ((W) v) := fun v => (S v).isTopologicalGroup
  have : ∀ v : P, T2Space ((W) v) := fun v => (S v).t2Space
  have : ∀ v : P, LocallyCompactSpace ((W) v) := fun v => (S v).locallyCompactSpace
  have : ∀ v : P, TotallyDisconnectedSpace ((W) v) := fun v => (S v).totallyDisconnectedSpace
  have : ∀ v : P, BorelSpace ((W) v) := fun _ => ⟨rfl⟩
  intro μ ν hμ hν hπ hρ a b z d kind
  let u := kpTensorCentralAverages p (kpTraceCoverRestriction D Ω)
  let av₀ := kpTensorCentralAverages m ((χ') χ)
  exact ∀ f : ∀ v : Y, SchwartzBruhat ((W) v.val),
    (∀ v, Function.support (f v) ⊆ kpRegularPowerLocus ((Tw) v.val)) →
    (∃ v, Function.support (f v) ⊆ kpEllipticPowerLocus ((Tw) v.val)) →
    ∃ (l : ∀ w, (L) w → ℂ) (y : ∀ w, B w → ℂ), C.HasMatchingTensor m p χ Ω Y l y kind ∧
      (∀ v, l (.inr v) = fArch (.inr v) ∧ y (.inr v) = uArch (.inr v)) ∧
      (∀ v ∉ Y, l (.inl v) = (l₀) (.inl v) ∧ y (.inl v) = u₀ (.inl v)) ∧
      (∀ v : Y, C.RealizesPowerTraces v.val (S v.val) (l (.inl v.val)) (y (.inl v.val))
        (μ v.val) (ν v.val) (a v.val) (b v.val) (f v)) ∧
      ∀ (s : KPTraceCentralTest Δ) (t : KPTraceCentralTest Γ)
          (A : H₀ →L[ℂ] H₀) (T : Lp ℂ 2 δ →L[ℂ] Lp ℂ 2 δ),
        s.μ = σ₀ → t.μ = τ → C.HasProductCuts hδ χ Ω dg (av₀ l) (u y) s t A T →
        let q₀ := ∏ v : Y, Character.distribution (ν v.val) (ρ v.val) (hρ v.val) (f v)
        let k := (∏ v : Y, a v.val) * z
        operatorTrace (kpLinearCompression K r A ⟨R,hR⟩) = q₀ * k ∧
          HasSum (fun j : X => if C.LiftsOutside e R hδ Y j.val then
            (∏ v : Y, Character.distribution (ν v.val) (π j v.val) (hπ j v.val) (f v)) * d j else 0)
            (q₀ * (k / ∏ v : Y, b v.val))

variable [BorelSpace (AdelicGL.determinantNormOne K (r+1))]
  {X : Set (Submodule ℂ (Lp ℂ 2 δ))}
  {U : X → Global.FinitePlace K → Type} [∀ j v, AddCommGroup (U j v)] [∀ j v, Module ℂ (U j v)]
variable [∀ w, BorelSpace (C.datum.localCocycle w).Extension]
  [T2Space (C.datum.cocycle.Extension ⧸ kpSplitCentreLift C.datum)]
  [LocallyCompactSpace (C.datum.cocycle.Extension ⧸ kpSplitCentreLift C.datum)]
  [SecondCountableTopology (C.datum.cocycle.Extension ⧸ kpSplitCentreLift C.datum)]
  {dg : Measure (C.datum.cocycle.Extension ⧸ kpSplitCentreLift C.datum)}
  [dg.IsHaarMeasure] [dg.IsMulRightInvariant] [IsFiniteMeasure δ]
  {E E₀ : Global.FinitePlace K → Type} [∀ v, AddCommGroup (E v)] [∀ v, Module ℂ (E v)]
  [∀ v, AddCommGroup (E₀ v)] [∀ v, Module ℂ (E₀ v)]

/-- With fixed units outside `Y` and matching at infinity, choose the uniform
weights together with an ordinary source factor certifying their scale. -/
theorem exists_weightedTensorOfKind (e : ∀ v : HeightOneSpectrum (𝓞 K),
      FiniteCompletion K v ≃+* (HeightOneSpectrum.adicAbv K v).Completion)
    (he : ∀ v, Continuous (e v)) (heK : ∀ v (x : K), e v (algebraMap K (FiniteCompletion K v) x) =
      algebraMap K (HeightOneSpectrum.adicAbv K v).Completion x)
    (R : CuspidalOperatorRealization K r) (hR : CuspidalPairPoles.IsTrivialOnSplitCentre R)
    (ho : KPSphericalOrbitalTransferStatement) (hr : 2 ≤ r+1) (hμ : dg.map projM = μG₀)
    (hn : δ ≠ 0) (hΩ : Compat χ Ω) (hX : IsKPSectorExpansion hδ C.ε.val Ω X)
    (σ₀ : Measure (Subgroup.center H)) [σ₀.IsHaarMeasure]
    (τ : Measure (Subgroup.center M)) [τ.IsHaarMeasure] (m : ∀ w : V, Measure (Subgroup.center ((L) w))) [∀ w, (m w).IsHaarMeasure]
    (p : ∀ w : V, Measure (Subgroup.center (B w))) [∀ w, (p w).IsHaarMeasure]
    (Y : Finset P) (ha : C.HasTameTargetsOutside e R Ω Y)
    (hunit : C.HasOutsideUnits Y (kpTensorCentralAverages m ((χ') χ) l₀)
      (kpTensorCentralAverages p (kpTraceCoverRestriction D Ω) u₀))
    (hχ : ∀ t : ℝ≥0ˣ, centralIdeleCharacter K χ (PositiveRealIdeles.full K t) = 1)
    (fArch : ∀ w : V, (L) w → ℂ) (uArch : ∀ w : V, B w → ℂ)
    (hinf : ∀ v : NumberField.InfinitePlace K,
      C.LocalTest (.inr v) (fArch (.inr v)) (uArch (.inr v)))
    (hstar : C.MatchesAtInfinity matchKind (kpTensorCentralAverages m ((χ') χ) fArch)
      (kpTensorCentralAverages p (kpTraceCoverRestriction D Ω) uArch))
    (S : ∀ v : P, LocalSplitData (projection ((Tw) v)))
    (π : ∀ j v, Representation ℂ ((W) v) (U j v))
    (h : ∀ j v, C.IsSectorModel v (S v) Ω hδ j.val (π j v))
    (ρ : ∀ v, Representation ℂ ((W) v) (E v)) (π₀ : ∀ v, Representation ℂ ((G) v) (E₀ v))
    (ht : ∀ v, C.IsFixedCentreTarget v e R (S v) Ω (ρ v) (π₀ v)) :
    letI : ∀ v : P, TopologicalSpace ((W) v) := fun v => (S v).topology
    letI : ∀ v : P, MeasurableSpace ((G) v) := fun _ => borel _
    letI : ∀ v : P, MeasurableSpace ((W) v) := fun _ => borel _
    ∀ (μ : ∀ v : P, Measure ((G) v)) (ν : ∀ v : P, Measure ((W) v))
      [∀ v, (μ v).IsHaarMeasure] [∀ v, (ν v).IsHaarMeasure] (hπ : ∀ j v, IsAdmissible (π j v))
      (hρ : ∀ v, IsAdmissible (ρ v)) (hπ₀ : ∀ v, IsAdmissible (π₀ v)),
      let F₀ := kpTensorCentralAverages m ((χ') χ) (fun w => match w with
        | .inl v => (l₀) (.inl v)
        | .inr v => fArch (.inr v))
      ∃ (a b : P → ℂ) (z : ℂ) (d : X → ℂ), (∀ v, a v ≠ 0 ∧ b v ≠ 0) ∧
        HasKPSourceFactor R hR ((ω) χ) σ₀ m F₀ Y μ π₀ hπ₀ z ∧
        (z ≠ 0 → (∏ v : Y, a v.val) * z / (∏ v : Y, b v.val) ≠ 0) ∧
        C.HasWeightedTensor hδ e R hR X dg σ₀ τ χ Ω m p fArch uArch Y S ρ π μ ν hπ hρ a b z d matchKind := by
  let : ∀ v : P, TopologicalSpace ((W) v) := fun v => (S v).topology
  let : ∀ v : P, MeasurableSpace ((G) v) := fun _ => borel _
  let : ∀ v : P, MeasurableSpace ((W) v) := fun _ => borel _
  have : ∀ v : P, IsTopologicalGroup ((W) v) := fun v => (S v).isTopologicalGroup
  have : ∀ v : P, T2Space ((W) v) := fun v => (S v).t2Space
  have : ∀ v : P, LocallyCompactSpace ((W) v) := fun v => (S v).locallyCompactSpace
  have : ∀ v : P, TotallyDisconnectedSpace ((W) v) := fun v => (S v).totallyDisconnectedSpace
  have : ∀ v : P, BorelSpace ((W) v) := fun _ => ⟨rfl⟩
  intro μ ν hμ₀ hν hπ hρ hπ₀
  let F₀ := kpTensorCentralAverages m ((χ') χ) (fun w => match w with
    | .inl v => (l₀) (.inl v)
    | .inr v => fArch (.inr v))
  let F := kpTensorCentralAverages p (kpTraceCoverRestriction D Ω) (fun w => match w with
    | .inl v => u₀ (.inl v)
    | .inr v => uArch (.inr v))
  obtain ⟨a,b,hab,hpow⟩ := HasOutsideUnits.exists_powerTensorOfKind matchKind C hunit ho hr hχ hΩ S μ ν
  obtain ⟨z,d,hz,hcomp⟩ := C.exists_weightedComparisonOfKind matchKind hδ e he heK R hR ho hr hμ hn hΩ hX
    σ₀ τ m p F₀ F Y ha S π h ρ π₀ ht μ ν hπ hρ hπ₀
  refine ⟨a,b,z,d,hab,hz,fun hnz => div_ne_zero (mul_ne_zero
    (Finset.prod_ne_zero_iff.mpr fun v _ => (hab v.val).1) hnz)
    (Finset.prod_ne_zero_iff.mpr fun v _ => (hab v.val).2),?_⟩
  intro f hreg hell
  obtain ⟨l,y,hm,hi,hu,htr⟩ := hpow fArch uArch hinf hstar f hreg hell
  refine ⟨l,y,hm,hi,hu,htr,?_⟩
  intro s t A T hs ht' hcut
  exact hcomp l y a b f s t A T htr
    (fun v hv => congrArg (centerAverage (p (.inl v)) (kpTraceCoverRestriction D Ω (.inl v))) (hu v hv).2)
    (fun v => congrArg (centerAverage (p (.inr v)) (kpTraceCoverRestriction D Ω (.inr v))) (hi v).2)
    (fun v hv => congrArg (centerAverage (m (.inl v)) ((χ') χ (.inl v))) (hu v hv).1)
    (fun v => congrArg (centerAverage (m (.inr v)) ((χ') χ (.inr v))) (hi v).1)
    (fun v => (hab v.val).2) ht' hs hm hcut

end KPTraceCoverData

namespace KPTraceCoverData
/-- Specialization to pointwise matching at infinity. -/
theorem exists_weightedTensor :
    type_of% (@exists_weightedTensorOfKind .pointwise) :=
  @exists_weightedTensorOfKind .pointwise
end KPTraceCoverData
end Langlands.KazhdanPatterson
