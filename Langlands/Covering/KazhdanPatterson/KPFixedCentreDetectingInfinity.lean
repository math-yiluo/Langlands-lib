import Langlands.Covering.KazhdanPatterson.KPFixedCentreSourceConvolution

/-! # Source detection with a fixed family of infinite tests -/
set_option Elab.async false
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 7500000
namespace Langlands.KazhdanPatterson

open _root_.MeasureTheory MeasureTheory.Measure Global Filter KTheory NumberField IsDedekindDomain
open NormalizedTwoCocycle.Extension (inl projection)
open scoped Classical
attribute [local instance] trivialCoefficientAction
variable {K : Type} [Field K] [NumberField K] {n r : ℕ} [NeZero n]
  {hζ : (primitiveRoots n K).Nonempty} {c : ℤ} (C : KPTraceCoverData hζ (r+1) c)
set_option quotPrecheck false
local notation "V" => KTheory.NumberFieldPlace K
local notation "L" => fun w => GeneralLinear (r+1) (KTheory.placeCompletion K w)
local notation "D" => C.datum
local notation "B" => fun w => NormalizedTwoCocycle.Extension ((D).localCocycle w)
open GeneralLinear GlobalClassFieldTheory.Reciprocity Automorphic BaseChange JacquetLanglands
open TraceFormula AdelicBlockDeterminantCharacter kpTraceCentreCoordinates
open scoped NNReal
private local instance splitMeasurable : MeasurableSpace ℝ≥0ˣ := borel _
local notation "H" => AdelicGL.determinantNormOne K (r+1)
local notation "M" => (D).cocycle.Extension ⧸ kpSplitCentreLift D
local notation "ω" => fun χ => kpTraceLinearCharacter (Nat.succ_pos r) (centralIdeleCharacter K χ).toMonoidHom
open _root_.CategoryTheory _root_.AlgebraicGeometry Langlands.Global.AdelicGroupPoints Langlands.GroupScheme
open Langlands.Global.RestrictionSplitCentre Langlands.Analysis Langlands.Analysis.OperatorIdeals
open GroupSchemeFunctions DiscreteHeckeIsolation
open scoped _root_.CategoryTheory.MonObj
attribute [local instance] kpGlobalLiftRationalGroup kpGlobalLiftContinuousGroup kpGlobalLiftSmoothGroup
  kpGlobalLiftFormsGroup kpGlobalLiftStableGroup kpGlobalLiftOperatorGroup

private local instance (K : Type) [Field K] (n : ℕ) :
    IsAffine (GroupScheme.GeneralLinear.groupScheme (Fin n) (CommRingCat.of K)).X.left :=
  GroupScheme.GeneralLinear.isAffine_groupScheme (Fin n) (CommRingCat.of K)
private local instance (K : Type) [Field K] (n : ℕ) :
    Smooth (GroupScheme.GeneralLinear.groupScheme (Fin n) (CommRingCat.of K)).X.hom :=
  GroupScheme.GeneralLinear.smoothStatement (Fin n) (CommRingCat.of K)

local notation "GLG" => GroupScheme.GeneralLinear.groupScheme (Fin (r + 1)) (CommRingCat.of K)
private local instance : BorelSpace ℝ≥0ˣ := ⟨rfl⟩
open GeneralLinearGroupPoints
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
local notation "χ'" => fun χ => kpTraceLinearRestriction (Nat.succ_ne_zero r) ((ω) χ)
private local instance (w : KTheory.NumberFieldPlace K) :
    MeasurableSpace (GeneralLinear (r+1) (KTheory.placeCompletion K w)) := borel _
private local instance (w : KTheory.NumberFieldPlace K) :
    BorelSpace (GeneralLinear (r+1) (KTheory.placeCompletion K w)) := ⟨rfl⟩
local notation "P" => Global.FinitePlace K

local notation "l₀" => fun w : V => kpTraceLinearTailUnit (r := r+1) w
local notation "e" => adelicHomeomorph K (r+1)
open GeneralLinearLocalChart
attribute [local instance] kpLinearFactorsCuspidalComplete
private local instance (v : Global.FinitePlace K) : TotallyDisconnectedSpace
    (PlaceGroupPoints K GLG (.inr v)) := GeneralLinearLocalChart.totallyDisconnectedSpace K r v

/-- Fixed infinite tests that detect an ordinary summand for every sufficiently
large finite set. The finite tests may depend on the set. -/
def HasKPDetectingInfinity (S : KPLinearIndex K r) (χ : IdeleClassGroup (𝓞 K) K →ₜ* ℂˣ)
    (σ₀ : Measure (Subgroup.center H)) (m : ∀ w : V, Measure (Subgroup.center ((L) w)))
    (fArch : ∀ w : V, (L) w → ℂ) : Prop :=
  (∀ v : NumberField.InfinitePlace K, Continuous (fArch (.inr v)) ∧ HasCompactSupport (fArch (.inr v))) ∧
  ∀ᶠ Y : Finset P in atTop, HasKPSourceDetection S.val S.property ((ω) χ) σ₀ m
    (kpTensorCentralAverages m ((χ') χ) (fun w => match w with
      | .inl v => (l₀) (.inl v)
      | .inr v => fArch (.inr v))) Y

namespace KPTraceCoverData
variable [BorelSpace (AdelicGL.determinantNormOne K (r+1))]
    [∀ w : KTheory.NumberFieldPlace K, MeasurableSpace (Subgroup.center (C.datum.localCocycle w).Extension)]
    [∀ w : KTheory.NumberFieldPlace K, BorelSpace (Subgroup.center (C.datum.localCocycle w).Extension)]
    {α : Measure ℝ≥0ˣ} {σ₀ : Measure (Subgroup.center (AdelicGL.determinantNormOne K (r+1)))}
    {τ : Measure (Subgroup.center (C.datum.cocycle.Extension ⧸ kpSplitCentreLift C.datum))}
    {m : ∀ w : KTheory.NumberFieldPlace K, Measure (Subgroup.center (GeneralLinear (r+1) (KTheory.placeCompletion K w)))}
    {p : ∀ w : KTheory.NumberFieldPlace K, Measure (Subgroup.center (C.datum.localCocycle w).Extension)}
    [∀ w, (m w).IsHaarMeasure] [∀ w, (p w).IsHaarMeasure]
    {b t : ℂ} {ψ : Subgroup.center (C.datum.cocycle.Extension ⧸ kpSplitCentreLift C.datum) →* ℂˣ}
    [α.IsHaarMeasure] [σ₀.IsHaarMeasure]
    {S : KPLinearIndex K r}

/-- An arbitrary nonzero factored infinite trace suffices for detection. -/
theorem RealizesRestrictedTensor.detectingInfinity
    (h : C.RealizesRestrictedTensor α σ₀ τ m p b t χ Ω ψ) (hb : b ≠ 0)
    (hχ : S.val.HasCentralCharacter χ) {fArch : ∀ w : V, (L) w → ℂ}
    (hinf : ∀ v : NumberField.InfinitePlace K,
      Continuous (fArch (.inr v)) ∧ HasCompactSupport (fArch (.inr v)))
    (hdet : HasKPInfiniteSourceTrace S fArch) : HasKPDetectingInfinity S χ σ₀ m fArch := by
  have hk : ((e).toMonoidHom.ker : Set (AdelicGroupPoints K GLG)).Finite := by
    apply (Set.finite_singleton 1).subset
    intro g hg
    exact (e).injective ((show (e) g = 1 from hg).trans (map_one (e)).symm)
  have ha := hdet.adelic n (kpLinearFactors S).bad (Finset.Subset.refl _)
  exact ⟨hinf,h.eventually_sourceDetection C hb hχ (e).continuous (e).toHomeomorph.isOpenMap hk hinf ha⟩

/-- The infinite family exists for each ordinary cuspidal summand, with the
centre and local measures fixed by the restricted tensor realization. -/
theorem RealizesRestrictedTensor.exists_detectingInfinity
    (h : C.RealizesRestrictedTensor α σ₀ τ m p b t χ Ω ψ) (hb : b ≠ 0)
    (hχ : S.val.HasCentralCharacter χ) :
    ∃ fArch, HasKPInfiniteSourceTrace S fArch ∧ HasKPDetectingInfinity S χ σ₀ m fArch := by
  obtain ⟨f,hf,ht⟩ := HasKPInfiniteSourceTrace.exists_family S
  exact ⟨f,hf,h.detectingInfinity C hb hχ ht hf⟩

end KPTraceCoverData
end Langlands.KazhdanPatterson
