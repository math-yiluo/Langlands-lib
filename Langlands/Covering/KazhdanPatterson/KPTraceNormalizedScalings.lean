import Langlands.Covering.KazhdanPatterson.KPTraceNormalizedArch
import Langlands.Covering.KazhdanPatterson.KPTraceCorrectedProduct

/-! # Explicit multipliers in the product matching conditions -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 8500000
set_option synthInstance.maxHeartbeats 300000
set_option maxRecDepth 8192
namespace Langlands.KazhdanPatterson
open _root_.MeasureTheory MeasureTheory.Measure Global Filter KTheory NumberField IsDedekindDomain
open NormalizedTwoCocycle.Extension (inl projection)
open scoped Classical
attribute [local instance] trivialCoefficientAction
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
local notation "Z" => Subgroup.center (D).cocycle.Extension
open TraceFormula AdelicBlockDeterminantCharacter kpTraceCentreCoordinates
open scoped NNReal
private local instance splitMeasurable : MeasurableSpace ℝ≥0ˣ := borel _
local notation "H" => AdelicGL.determinantNormOne K (r+1)
local notation "M" => (D).cocycle.Extension ⧸ kpSplitCentreLift D
open BaseChange JacquetLanglands KPArchRadial Correspondence
open scoped KPTracePlace Matrix.Norms.Operator
local notation "∞K" => NumberField.InfinitePlace K
local notation "G" => GeneralLinear (r+1) ℂ
local notation "ω" => fun χ => kpTraceLinearCharacter (Nat.succ_pos r) (centralIdeleCharacter K χ).toMonoidHom
local notation "ξ" => fun χ => kpTraceLinearRestriction (Nat.succ_ne_zero r) ((ω) χ)
local notation "η" => kpTraceCoverRestriction D
variable (S₀ : Finset (Global.FinitePlace K)) (d : ∀ v : S₀, C.Component v.val)
local notation "i" => fun v : S₀ => (Sum.inl v.val : V)
local notation "A" => fun v : S₀ => C.tracePlace (d v)

/-- The local central measure conditions used for the product multipliers. -/
def PrescribedMeasures [IsTotallyComplex K]
    [ms : ∀ w : V, MeasurableSpace (Subgroup.center ((L) w))]
    [ps : ∀ w : V, MeasurableSpace (Subgroup.center (B w))]
    (m : ∀ w : V, Measure (Subgroup.center ((L) w))) (p : ∀ w : V, Measure (Subgroup.center (B w))) : Prop :=
  (∀ v : S₀, @FiniteMeasures K _ _ n r _ hζ c C v.val (d v) (ms (i v)) (ps (i v)) (m (i v)) (p (i v))) ∧
    ∀ v : ∞K, C.ArchMeasures v (m (.inr v)) (p (.inr v))

/-- The prescribed measures give a common choice of test multipliers for the
fixed and varying places and every successor convolution index. -/
def NormalizedScalingsStatement [IsTotallyComplex K] : Prop :=
  ∀ [MeasurableSpace (Subgroup.center H)] [MeasurableSpace (Subgroup.center M)]
    [∀ w : V, MeasurableSpace (Subgroup.center ((L) w))]
    [∀ w : V, MeasurableSpace (Subgroup.center (B w))]
    {α : Measure ℝ≥0ˣ} {ν : Measure (Subgroup.center H)} {ρ : Measure (Subgroup.center M)}
    {m : ∀ w : V, Measure (Subgroup.center ((L) w))} {p : ∀ w : V, Measure (Subgroup.center (B w))}
    {b t : ℂ} {χ : IdeleClassGroup (𝓞 K) K →ₜ* ℂˣ} {Ω : Z →* ℂˣ} {ψ : Subgroup.center M →* ℂˣ}
    [∀ w : V, BorelSpace (Subgroup.center ((L) w))]
    (_ : C.PrescribedMeasures S₀ d m p)
    (_ : C.RealizesRestrictedTensor α ν ρ m p b t χ Ω ψ)
    (_ : ∀ x : ℝ≥0ˣ, centralIdeleCharacter K χ (PositiveRealIdeles.full K x) = 1)
    (Q : S₀ → Prop) (y : ∀ v : S₀, (A v).Test), (∀ v, Q v → (A v).IntegralPair (y v)) →
    letI := C.topology
    letI := C.group
    ∀ [∀ w : V, BorelSpace (Subgroup.center (B w))],
    C.ProductScalings S₀ d m p χ Ω Q y (fun _ => 1) (fun v => (A v).finiteMultiplier)
      (fun _ => (kpCenterDegree (r+1) n c : ℝ≥0)⁻¹)

theorem normalizedScalings [IsTotallyComplex K] : C.NormalizedScalingsStatement S₀ d := by
  let := C.topology
  let := C.group
  let := (D).adelicTopology
  intro _ _ ms ps α ν ρ m p b t χ Ω ψ _ hmp h hsplit Q y hy _
  unfold RealizesRestrictedTensor at h
  let β : ∞K → ℝ≥0 := fun _ => (kpCenterDegree (r+1) n c : ℝ≥0)⁻¹
  have hβ (v : ∞K) : 0 < β v := inv_pos.mpr (Nat.cast_pos.mpr
    (Nat.pos_of_dvd_of_pos (kpCenterDegree_dvd _ _ _) (NeZero.pos n)))
  refine ⟨fun _ => one_pos,fun v => (A v).finiteMultiplier_pos,hβ,?_,?_⟩
  · intro v x hx hx'
    let F := (HeightOneSpectrum.adicAbv K v.val).Completion
    let : MeasurableSpace (Subgroup.center (GeneralLinear (r+1) F)) := ms (i v)
    have : BorelSpace (Subgroup.center (GeneralLinear (r+1) F)) :=
      inferInstanceAs (BorelSpace (Subgroup.center ((L) (i v))))
    have hm := (C.normalizedFinite (d v) (hmp.1 v)).2
    exact hm χ Ω h.1 _ _ (h.2.2.2.1 v) (h.2.2.2.2.1 v) (Q v) x
      (fun hv => (hx hv).symm ▸ hy v hv) hx'
  intro _ _ μ _ R j f u hfu t₀
  have ht (v : ∞K) : kpTraceInputAt D C.ε.val (.inr v) (t₀ (.inr v)) :=
    C.archScale_input β u v (hfu.input v)
  refine ⟨fun v => ⟨(hfu.localTest v).1,(hfu.localTest v).2.1,(ht v).2⟩,?_,hfu.linearSmooth,ht,?_⟩
  · apply kpTraceInfiniteMatch.of_trivial_sign C _ _ (Or.inr inferInstance)
    intro x hx v
    obtain ⟨hξ,hη,hε,ha⟩ := C.archCentre_characters v χ Ω h.1 hsplit
    dsimp only [t₀,archScale]
    rw [hfu.1 v,hfu.2 v]
    exact (hmp.2 v).2 _ _ hξ hη hε ha μ (R v) (j+1) x hx.isRegularSemisimple
  · intro _ _ μ₀ _
    exact C.archScale_convolution β hβ u μ₀ (hfu.convolution μ₀)

end KPTraceCoverData
end Langlands.KazhdanPatterson
