import Langlands.Covering.KazhdanPatterson.KPFixedCentreWeightedTensor
import Langlands.Covering.KazhdanPatterson.KPFixedCentreSourceDetection

/-! # Normalizing the selected sum by a detecting source trace -/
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
section Products
variable {I Q : Type} {G : Q → Type} [∀ v, Group (G v)] [∀ v, TopologicalSpace (G v)]
    [∀ v, IsTopologicalGroup (G v)] [∀ v, T2Space (G v)] [∀ v, LocallyCompactSpace (G v)]
    [∀ v, TotallyDisconnectedSpace (G v)] [∀ v, MeasurableSpace (G v)] [∀ v, BorelSpace (G v)]
    {U : I → Q → Type} [∀ i v, AddCommGroup (U i v)] [∀ i v, Module ℂ (U i v)]
    {E : Q → Type} [∀ v, AddCommGroup (E v)] [∀ v, Module ℂ (E v)]
    (μ : ∀ v, Measure (G v)) [∀ v, (μ v).IsHaarMeasure]
    (ρ : ∀ v, Representation ℂ (G v) (E v)) (hρ : ∀ v, IsAdmissible (ρ v))
    (π : ∀ i v, Representation ℂ (G v) (U i v)) (hπ : ∀ i v, IsAdmissible (π i v))
    (A : I → Prop) (d : I → ℂ) {Y : Finset Q}

/-- The target product equals a convergent sum of selected trace products
with specified weights. -/
def HasKPWeightedTraceProduct (f : ∀ v : Y, SchwartzBruhat (G v.val)) : Prop :=
  HasSum (fun i => if A i then
    (∏ v : Y, Character.distribution (μ v.val) (π i v.val) (hπ i v.val) (f v)) * d i else 0)
    (∏ v : Y, Character.distribution (μ v.val) (ρ v.val) (hρ v.val) (f v))

variable {μ ρ hρ π hπ A d} {f : ∀ v : Y, SchwartzBruhat (G v.val)}

/-- Divide all coefficients by the same nonzero scalar. -/
theorem HasKPWeightedTraceProduct.of_scaled {c : ℂ} (hc : c ≠ 0)
    (h : HasSum (fun i => if A i then
      (∏ v : Y, Character.distribution (μ v.val) (π i v.val) (hπ i v.val) (f v)) * d i else 0)
      ((∏ v : Y, Character.distribution (μ v.val) (ρ v.val) (hρ v.val) (f v)) * c)) :
    HasKPWeightedTraceProduct μ ρ hρ π hπ A (fun i => d i * c⁻¹) f := by
  unfold HasKPWeightedTraceProduct
  simpa only [ite_mul, zero_mul, mul_assoc, mul_inv_cancel₀ hc, mul_one] using h.mul_right c⁻¹

/-- Nonvanishing of every target factor detects a single selected term
nonvanishing at every place, without sign assumptions on the weights. -/
theorem HasKPWeightedTraceProduct.exists_nonzero (h : HasKPWeightedTraceProduct μ ρ hρ π hπ A d f)
    (h0 : ∀ v : Y, Character.distribution (μ v.val) (ρ v.val) (hρ v.val) (f v) ≠ 0) :
    ∃ i, A i ∧ d i ≠ 0 ∧
      ∀ v : Y, Character.distribution (μ v.val) (π i v.val) (hπ i v.val) (f v) ≠ 0 := by
  unfold HasKPWeightedTraceProduct at h
  by_contra hn
  have he (i : I) : (if A i then
      (∏ v : Y, Character.distribution (μ v.val) (π i v.val) (hπ i v.val) (f v)) * d i else 0) = 0 := by
    split_ifs with hi
    · by_contra hx
      obtain ⟨hp,hd⟩ := mul_ne_zero_iff.mp hx
      exact hn ⟨i,hi,hd,fun v => Finset.prod_ne_zero_iff.mp hp v (Finset.mem_univ _)⟩
    · rfl
  simp_rw [he] at h
  exact (Finset.prod_ne_zero_iff.mpr (fun v _ => h0 v)) (h.unique hasSum_zero)

end Products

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

variable [BorelSpace (AdelicGL.determinantNormOne K (r+1))]
  {X : Set (Submodule ℂ (Lp ℂ 2 δ))}
  {U : X → Global.FinitePlace K → Type} [∀ j v, AddCommGroup (U j v)] [∀ j v, Module ℂ (U j v)]
variable [∀ w, BorelSpace (C.datum.localCocycle w).Extension]
  {dg : Measure (C.datum.cocycle.Extension ⧸ kpSplitCentreLift C.datum)}
  [dg.IsHaarMeasure] [dg.IsMulRightInvariant] [IsFiniteMeasure δ]
  {E E₀ : Global.FinitePlace K → Type} [∀ v, AddCommGroup (E v)] [∀ v, Module ℂ (E v)]
  [∀ v, AddCommGroup (E₀ v)] [∀ v, Module ℂ (E₀ v)]

/-- A detecting tuple yields normalized weights independent of all tests on
`Y`. Each product identity applies when the matching pair admits the cuts. -/
theorem exists_normalizedProductsOfKind (e : ∀ v : HeightOneSpectrum (𝓞 K),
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
    (hdet : HasKPSourceDetection R hR ((ω) χ) σ₀ m
      (kpTensorCentralAverages m ((χ') χ) (fun w => match w with
        | .inl v => (l₀) (.inl v)
        | .inr v => fArch (.inr v))) Y)
    (S : ∀ v : P, LocalSplitData (projection ((Tw) v)))
    (π : ∀ j v, Representation ℂ ((W) v) (U j v))
    (h : ∀ j v, C.IsSectorModel v (S v) Ω hδ j.val (π j v))
    (ρ : ∀ v, Representation ℂ ((W) v) (E v)) (π₀ : ∀ v, Representation ℂ ((G) v) (E₀ v))
    (ht : ∀ v, C.IsFixedCentreTarget v e R (S v) Ω (ρ v) (π₀ v)) :
    letI : ∀ v : P, TopologicalSpace ((W) v) := fun v => (S v).topology
    letI : ∀ v : P, MeasurableSpace ((G) v) := fun _ => borel _
    letI : ∀ v : P, MeasurableSpace ((W) v) := fun _ => borel _
    haveI : ∀ v : P, IsTopologicalGroup ((W) v) := fun v => (S v).isTopologicalGroup
    haveI : ∀ v : P, T2Space ((W) v) := fun v => (S v).t2Space
    haveI : ∀ v : P, LocallyCompactSpace ((W) v) := fun v => (S v).locallyCompactSpace
    haveI : ∀ v : P, TotallyDisconnectedSpace ((W) v) := fun v => (S v).totallyDisconnectedSpace
    haveI : ∀ v : P, BorelSpace ((W) v) := fun _ => ⟨rfl⟩
    ∀ (μ : ∀ v : P, Measure ((G) v)) (ν : ∀ v : P, Measure ((W) v))
      [∀ v, (μ v).IsHaarMeasure] [∀ v, (ν v).IsHaarMeasure] (hπ : ∀ j v, IsAdmissible (π j v))
      (hρ : ∀ v, IsAdmissible (ρ v)) (_ : ∀ v, IsAdmissible (π₀ v)),
      ∃ (a b : P → ℂ) (d : X → ℂ), (∀ v, a v ≠ 0 ∧ b v ≠ 0) ∧
        ∀ f : ∀ v : Y, SchwartzBruhat ((W) v.val),
          (∀ v, Function.support (f v) ⊆ kpRegularPowerLocus ((Tw) v.val)) →
          (∃ v, Function.support (f v) ⊆ kpEllipticPowerLocus ((Tw) v.val)) →
          ∃ (l : ∀ w, (L) w → ℂ) (y : ∀ w, B w → ℂ), C.HasMatchingTensor m p χ Ω Y l y matchKind ∧
            (∀ v, l (.inr v) = fArch (.inr v) ∧ y (.inr v) = uArch (.inr v)) ∧
            (∀ v ∉ Y, l (.inl v) = (l₀) (.inl v) ∧ y (.inl v) = u₀ (.inl v)) ∧
            (∀ v : Y, C.RealizesPowerTraces v.val (S v.val) (l (.inl v.val)) (y (.inl v.val))
              (μ v.val) (ν v.val) (a v.val) (b v.val) (f v)) ∧
            ∀ (s : KPTraceCentralTest Δ) (t : KPTraceCentralTest Γ)
                (A : H₀ →L[ℂ] H₀) (T : Lp ℂ 2 δ →L[ℂ] Lp ℂ 2 δ),
              s.μ = σ₀ → t.μ = τ → C.HasProductCuts hδ χ Ω dg (kpTensorCentralAverages m ((χ') χ) l)
                (kpTensorCentralAverages p (kpTraceCoverRestriction D Ω) y) s t A T →
              HasKPWeightedTraceProduct ν ρ hρ π hπ (fun j : X => C.LiftsOutside e R hδ Y j.val) d f := by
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
  obtain ⟨_,_,_,_,_,_,h₂,hsc,_,hlc,_,_,_,htm,hkm,hsm⟩ := C.tensorTopology (Nat.succ_ne_zero r)
  let : SecondCountableTopology H := Topology.IsEmbedding.subtypeVal.secondCountableTopology
  let : T2Space H := Topology.IsEmbedding.subtypeVal.t2Space
  obtain ⟨z,hz,hsrc⟩ := HasKPSourceDetection.exists_factor R hR e he heK ((ω) χ) σ₀ m F₀ Y μ π₀ hπ₀
    (fun v => (ht v).2.2.2.2.1) (fun v => (ht v).1) hdet
  obtain ⟨a,b,z',d,hab,_,_,hcomp⟩ := C.exists_weightedTensorOfKind matchKind hδ e he heK R hR ho hr hμ hn hΩ hX
    σ₀ τ m p Y ha hunit hχ fArch uArch hinf hstar S π h ρ π₀ ht μ ν hπ hρ hπ₀
  let k := (∏ v : Y, a v.val) * z / (∏ v : Y, b v.val)
  have hk : k ≠ 0 := div_ne_zero (mul_ne_zero
    (Finset.prod_ne_zero_iff.mpr fun v _ => (hab v.val).1) hz)
    (Finset.prod_ne_zero_iff.mpr fun v _ => (hab v.val).2)
  refine ⟨a,b,fun j => d j * k⁻¹,hab,?_⟩
  intro f hreg hell
  obtain ⟨l,y,hm,hi,hu,htr,hpair⟩ := hcomp f hreg hell
  refine ⟨l,y,hm,hi,hu,htr,?_⟩
  intro s t A T hs ht' hcut
  obtain ⟨htrace,hsum⟩ := hpair s t A T hs ht' hcut
  obtain ⟨hp,hw,_,hf,_,hA,_⟩ := hcut
  choose l' y' hy using htr
  have hval := hsrc l' _ s A (fun v => congrArg (centerAverage (m (.inl v.val))
    ((χ') χ (.inl v.val))) (hy v).1)
    (fun v hv => congrArg (centerAverage (m (.inl v)) ((χ') χ (.inl v))) (hu v hv).1)
    (fun v => congrArg (centerAverage (m (.inr v)) ((χ') χ (.inr v))) (hi v).1) hw hs hp.1 hf hA
  have heq : (∏ v : Y, Character.distribution (μ v.val) (π₀ v.val) (hπ₀ v.val) (l' v)) =
      ∏ v : Y, a v.val * Character.distribution (ν v.val) (ρ v.val) (hρ v.val) (f v) := by
    refine Finset.prod_congr rfl fun v _ => ?_
    exact (hy v).2.2.2 (ρ v.val) (π₀ v.val) (hρ v.val) (hπ₀ v.val) (ht v.val).2.2
  rw [heq, Finset.prod_mul_distrib, mul_comm (∏ v : Y, a v.val), mul_assoc] at hval
  rw [← mul_div_assoc, ← htrace, hval, mul_div_assoc] at hsum
  exact HasKPWeightedTraceProduct.of_scaled hk hsum

end KPTraceCoverData

namespace KPTraceCoverData
/-- Specialization to pointwise matching at infinity. -/
theorem exists_normalizedProducts :
    type_of% (@exists_normalizedProductsOfKind .pointwise) :=
  @exists_normalizedProductsOfKind .pointwise
end KPTraceCoverData
end Langlands.KazhdanPatterson
