import Langlands.Covering.KazhdanPatterson.KPFixedCentrePowerCompression
import Langlands.Covering.KazhdanPatterson.KPFixedCentreSourceFactor

/-! # Weighted comparison with the local targets on a fixed set of places -/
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

/-- With both complements fixed, a source coefficient and sector coefficients
compare all realizations of the local trace identities. -/
def HasWeightedComparison (e : ∀ v : HeightOneSpectrum (𝓞 K),
      FiniteCompletion K v ≃+* (HeightOneSpectrum.adicAbv K v).Completion)
    (R : CuspidalOperatorRealization K r) (hR : CuspidalPairPoles.IsTrivialOnSplitCentre R)
    (X : Set (Submodule ℂ (Lp ℂ 2 δ))) (dg : Measure M) [dg.IsHaarMeasure] [dg.IsMulRightInvariant]
    (σ₀ : Measure (Subgroup.center H)) (τ : Measure (Subgroup.center M)) (χ : IdeleClassGroup (𝓞 K) K →ₜ* ℂˣ)
    (Ω : Z →* ℂˣ) (m : ∀ w : V, Measure (Subgroup.center ((L) w)))
    (p : ∀ w, Measure (Subgroup.center (B w))) (F₀ : ∀ w, (L) w → ℂ) (F : ∀ w, B w → ℂ)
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
      (_ : ∀ v, IsAdmissible (ρ v)) (_ : ℂ) (_ : X → ℂ)
      (_ : optParam InfiniteMatchKind .pointwise), Prop := by
  let : ∀ v : P, TopologicalSpace ((W) v) := fun v => (S v).topology
  let : ∀ v : P, MeasurableSpace ((G) v) := fun _ => borel _
  let : ∀ v : P, MeasurableSpace ((W) v) := fun _ => borel _
  have : ∀ v : P, IsTopologicalGroup ((W) v) := fun v => (S v).isTopologicalGroup
  have : ∀ v : P, T2Space ((W) v) := fun v => (S v).t2Space
  have : ∀ v : P, LocallyCompactSpace ((W) v) := fun v => (S v).locallyCompactSpace
  have : ∀ v : P, TotallyDisconnectedSpace ((W) v) := fun v => (S v).totallyDisconnectedSpace
  have : ∀ v : P, BorelSpace ((W) v) := fun _ => ⟨rfl⟩
  intro μ ν hμ hν hπ hρ z d kind
  let u := kpTensorCentralAverages p (kpTraceCoverRestriction D Ω)
  let u₀ := kpTensorCentralAverages m ((χ') χ)
  exact ∀ (l : ∀ w, (L) w → ℂ) (y : ∀ w, B w → ℂ) (a b : P → ℂ)
      (f : ∀ v : Y, SchwartzBruhat ((W) v.val)) (s : KPTraceCentralTest Δ) (t : KPTraceCentralTest Γ)
      (A : H₀ →L[ℂ] H₀) (T : Lp ℂ 2 δ →L[ℂ] Lp ℂ 2 δ),
    (∀ v : Y, C.RealizesPowerTraces v.val (S v.val) (l (.inl v.val)) (y (.inl v.val))
        (μ v.val) (ν v.val) (a v.val) (b v.val) (f v)) →
    (∀ v ∉ Y, u y (.inl v) = F (.inl v)) → (∀ v, u y (.inr v) = F (.inr v)) →
    (∀ v ∉ Y, u₀ l (.inl v) = F₀ (.inl v)) → (∀ v, u₀ l (.inr v) = F₀ (.inr v)) →
    (∀ v : Y, b v.val ≠ 0) → t.μ = τ → s.μ = σ₀ →
    C.HasMatchingTensor m p χ Ω Y l y kind →
    C.HasProductCuts hδ χ Ω dg (u₀ l) (u y) s t A T →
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

/-- For a family of fixed-centre local targets of the source, compare their
trace products with those of the covered sector lifting outside `Y`. -/
theorem exists_weightedComparisonOfKind (e : ∀ v : HeightOneSpectrum (𝓞 K),
      FiniteCompletion K v ≃+* (HeightOneSpectrum.adicAbv K v).Completion)
    (he : ∀ v, Continuous (e v)) (heK : ∀ v (x : K), e v (algebraMap K (FiniteCompletion K v) x) =
      algebraMap K (HeightOneSpectrum.adicAbv K v).Completion x)
    (R : CuspidalOperatorRealization K r) (hR : CuspidalPairPoles.IsTrivialOnSplitCentre R)
    (ho : KPSphericalOrbitalTransferStatement) (hr : 2 ≤ r+1) (hμ : dg.map projM = μG₀)
    (hn : δ ≠ 0) (hΩ : Compat χ Ω) (hX : IsKPSectorExpansion hδ C.ε.val Ω X)
    (σ₀ : Measure (Subgroup.center H)) [σ₀.IsHaarMeasure]
    (τ : Measure (Subgroup.center M)) [τ.IsHaarMeasure] (m : ∀ w : V, Measure (Subgroup.center ((L) w))) [∀ w, (m w).IsHaarMeasure]
    (p : ∀ w : V, Measure (Subgroup.center (B w))) [∀ w, (p w).IsHaarMeasure]
    (F₀ : ∀ w, (L) w → ℂ) (F : ∀ w, B w → ℂ) (Y : Finset P) (ha : C.HasTameTargetsOutside e R Ω Y)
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
      ∃ z d, HasKPSourceFactor R hR ((ω) χ) σ₀ m F₀ Y μ π₀ hπ₀ z ∧
        C.HasWeightedComparison hδ e R hR X dg σ₀ τ χ Ω m p F₀ F Y S ρ π μ ν hπ hρ z d matchKind := by
  let : ∀ v : P, TopologicalSpace ((W) v) := fun v => (S v).topology
  let : ∀ v : P, MeasurableSpace ((G) v) := fun _ => borel _
  let : ∀ v : P, MeasurableSpace ((W) v) := fun _ => borel _
  have : ∀ v : P, IsTopologicalGroup ((W) v) := fun v => (S v).isTopologicalGroup
  have : ∀ v : P, T2Space ((W) v) := fun v => (S v).t2Space
  have : ∀ v : P, LocallyCompactSpace ((W) v) := fun v => (S v).locallyCompactSpace
  have : ∀ v : P, TotallyDisconnectedSpace ((W) v) := fun v => (S v).totallyDisconnectedSpace
  have : ∀ v : P, BorelSpace ((W) v) := fun _ => ⟨rfl⟩
  intro μ ν hμ₀ hν hπ hρ hπ₀
  obtain ⟨d,hd⟩ := C.exists_powerCompressionOfKind matchKind hδ e R hR ho hr hμ hn hΩ hX τ m p F Y ha S π h μ ν hπ
  obtain ⟨_,_,_,_,_,_,h₂,hsc,_,hlc,_,_,_,htm,hkm,hsm⟩ := C.tensorTopology (Nat.succ_ne_zero r)
  let : SecondCountableTopology H := Topology.IsEmbedding.subtypeVal.secondCountableTopology
  let : T2Space H := Topology.IsEmbedding.subtypeVal.t2Space
  obtain ⟨z,hz⟩ := kpSourceAction.exists_factor R hR e he heK ((ω) χ) σ₀ m F₀ Y μ π₀ hπ₀
    (fun v => (ht v).2.2.2.2.1) (fun v => (ht v).1)
  refine ⟨z,d,hz,?_⟩
  intro l y a b f s t A T htr hout hinf hout₀ hinf₀ hb hτ hσ₀ hm hcut
  have hs : s.μ.IsHaarMeasure := hσ₀.symm ▸ inferInstanceAs σ₀.IsHaarMeasure
  have hsum := hd l y a b f s t A T htr hout hinf hb hτ hs hm hcut
  obtain ⟨hp,hw,_,hf,_,hA,_⟩ := hcut
  choose l' y' hy using htr
  have hsrc := hz l' _ s A (fun v => congrArg (centerAverage (m (.inl v.val))
    ((χ') χ (.inl v.val))) (hy v).1) hout₀ hinf₀ hw hσ₀ hp.1 hf hA
  have heq : (∏ v : Y, Character.distribution (μ v.val) (π₀ v.val) (hπ₀ v.val) (l' v)) =
      ∏ v : Y, a v.val * Character.distribution (ν v.val) (ρ v.val) (hρ v.val) (f v) := by
    refine Finset.prod_congr rfl fun v _ => ?_
    exact (hy v).2.2.2 (ρ v.val) (π₀ v.val) (hρ v.val) (hπ₀ v.val) (ht v.val).2.2
  rw [heq, Finset.prod_mul_distrib, mul_comm (∏ v : Y, a v.val), mul_assoc] at hsrc
  refine ⟨hsrc,?_⟩
  rw [hsrc, mul_div_assoc] at hsum
  exact hsum

end KPTraceCoverData

namespace KPTraceCoverData
/-- Specialization to pointwise matching at infinity. -/
theorem exists_weightedComparison :
    type_of% (@exists_weightedComparisonOfKind .pointwise) :=
  @exists_weightedComparisonOfKind .pointwise
end KPTraceCoverData
end Langlands.KazhdanPatterson
