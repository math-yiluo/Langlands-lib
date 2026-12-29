import Langlands.Endoscopy.GenericIntertwining.CompactAdjointValue

noncomputable section
set_option maxHeartbeats 2500000
set_option backward.isDefEq.respectTransparency.types false
open Filter Topology MeasureTheory
open scoped ComplexConjugate
namespace Langlands.Endoscopy.GenericIntertwining

theorem LeviParabolic.HasFlatExtensions.pullback
    {G : Type*} [Group G] [TopologicalSpace G] [LocallyCompactSpace G]
    [NonarchimedeanGroup G] {M K : Subgroup G} {P : LeviParabolic M}
    {V : Type*} [AddCommGroup V] [Module ℂ V] {Λ Ξ : Type*} {π : Λ → Representation ℂ M V}
    (h : P.HasFlatExtensions K π) (r : Ξ → Λ) : P.HasFlatExtensions K (fun z => π (r z)) := by
  intro t f
  obtain ⟨g, hg, he⟩ := h (r t) f
  exact ⟨fun z => g (r z), fun s u => hg (r s) (r u), he⟩

namespace BlockLine.Operators
open GeneralLinear NormalizedIntertwining BlockModels HarmonicAnalysis
universe u v
variable {p : ℕ} [Fact p.Prime] {F : PadicField.{u} p}
attribute [local instance] fieldTopology fieldValuativeRel fieldLocal fieldTopologicalRing fieldT2
  glLocallyCompact glNonarchimedean
local notation "T₀" => F.canonicalTopologicalData
local instance valueCountable : SecondCountableTopology F.Carrier := (T₀).secondCountableTopology
local instance valueGroupMeasurable (n : ℕ) : MeasurableSpace (GeneralLinear n F.Carrier) := borel _
local instance valueGroupBorel (n : ℕ) : BorelSpace (GeneralLinear n F.Carrier) := ⟨rfl⟩
variable {N : ℕ} {B : BlockShape N} {ψ : UnitaryAdditiveCharacter F.Carrier}
    {ν : LocalFactor.PadicAbelian.SelfDualHaar F.canonicalTopologicalData ψ}
    {π : Blocks.{u,max u v} F.canonicalTopologicalData B} {w : Equiv.Perm (Fin B.length)}
    (X : Operators.{u,v} ν w π)
    (Y : Operators.{u,v} (B := permutedShape B w) ν w⁻¹ (permutedBlocks w π))
    (hπ : ∀ i, (π i).representation.IsIrreducible ∧ F.canonicalTopologicalData.IsTempered
      (π i).representation)
local notation "P₀" => Parabolic.toLevi (standard F B)
local notation "Q₀" => blockTarget F B w
local notation "K₀" => maximalCompact T₀ N
local notation "A₀" => permutedShape B w
local notation "π'" => permutedBlocks w π
local notation "τ" => leviAction F B π
local notation "sp" s => permutedParameter w s
local notation "ref" s => (fun i => -conj (s i))

/-- An entire denominator for the corrected operator in the compact picture. -/
def correctedDenominator (s : Fin B.length → ℂ) : ℂ := X.dualShift s * X.R.denAt s

private theorem regular_on_curve {r : ℂ → Fin B.length → ℂ}
    (ha : AnalyticOnNhd ℂ r Set.univ) (h0 : r 0 = 0) (t : ℂ) :
    ∀ᶠ z in 𝓝[≠] t, X.R.IsRegularAt (r z) := by
  have hd : AnalyticOnNhd ℂ (fun z => X.R.denAt (r z)) Set.univ :=
    fun z hz => (isEntire_regularEval T₀ X.R.den _ (Set.mem_univ _)).comp (ha z hz)
  by_contra h
  have hz : ∃ᶠ z in 𝓝[≠] t, X.R.denAt (r z) = 0 := h
  have he := congrFun (hd.eq_of_frequently_eq (g := fun _ => (0 : ℂ)) analyticOnNhd_const hz) 0
  exact X.presentation.regular (by simpa only [h0] using he)

include hπ

theorem regularDirect_meromorphic {r : ℂ → Fin B.length → ℂ}
    (ha : AnalyticOnNhd ℂ r Set.univ) (h0 : r 0 = 0) :
    (P₀).MeromorphicEntry Q₀ K₀ (fun z => τ (r z)) (fun z => X.regularDirect (r z)) := by
  refine ⟨fun z => X.correctedDenominator (r z), ?_, ⟨0, ?_⟩, ?_⟩
  · intro z hz
    have hd : AnalyticAt ℂ (fun z => X.dualShift (r z)) z :=
      (isEntire_normalizingNumerator T₀ w X.D _ (Set.mem_univ _)).comp
        (f := fun z => -r z) (ha z hz).neg
    exact hd.mul ((isEntire_regularEval T₀ X.R.den _ (Set.mem_univ _)).comp (ha z hz))
  · change X.correctedDenominator (r 0) ≠ 0
    rw [h0]
    exact mul_ne_zero (X.dualShift_ne_zero hπ) X.presentation.regular
  intro f hf
  obtain ⟨n, c, g, hc, hg, he⟩ := commonEntry_expansion X.R ha f hf
  refine ⟨n, fun i z => normalizingNumerator T₀ w X.L (r z) * c i z, g,
    fun i z hz => ((isEntire_normalizingNumerator T₀ w X.L _ (Set.mem_univ _)).comp
      (ha z hz)).mul (hc i z hz), hg, ?_⟩
  intro z hz
  have hb : X.dualShift (r z) ≠ 0 := left_ne_zero_of_mul hz
  have hd : X.R.denAt (r z) ≠ 0 := right_ne_zero_of_mul hz
  change X.correctedDenominator (r z) • (X.correction (r z) • commonEntry X.R (r z) (f z)) = _
  rw [he, Finset.smul_sum, Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [smul_smul, smul_smul]
  congr 1
  unfold correctedDenominator correction
  field_simp

theorem regularReturn_meromorphic {r : ℂ → Fin B.length → ℂ}
    (ha : AnalyticOnNhd ℂ r Set.univ) (h0 : r 0 = 0) :
    (Q₀).MeromorphicEntry P₀ K₀ (fun z => τ (r z)) (fun z => regularReturn π w Y (r z)) := by
  have hs : AnalyticOnNhd ℂ (fun z => sp (r z)) Set.univ :=
    fun z hz => ((permutedParameterCLM w).analyticAt _).comp (ha z hz)
  obtain ⟨d, hd, hn, he⟩ := Y.regularDirect_meromorphic (fun i => hπ (w⁻¹ i)) hs
    (by rw [h0]; rfl)
  refine ⟨d, hd, hn, fun f hf => ?_⟩
  obtain ⟨n, c, g, hc, hg, hv⟩ := he _ (toPermuted_flat (π := π) (w := w) (r := r) hf)
  refine ⟨n, c, fun i z => returnTarget π w (r z) (g i z), hc,
    fun i => returnTarget_flat (π := π) (w := w) (r := r) (hg i), ?_⟩
  intro z hz
  have h := congrArg (returnTarget π w (r z)) (hv z hz)
  rw [map_smul, map_sum] at h
  exact h.trans (Finset.sum_congr rfl fun _ _ => map_smul _ _ _)

variable (μ : Measure (GeneralLinear N F.Carrier)) [SFinite μ] [μ.IsMulLeftInvariant]
    [IsFiniteMeasureOnCompacts μ]

private theorem regular_adjoint_chamber (b : InvariantPositiveForm (τ 0)) :
    ∃ c : ℝ, ∀ s, Chamber w c s → X.R.IsRegularAt s → Y.R.IsRegularAt (sp (ref s)) →
      IsCompactAdjoint K₀ μ b P₀ Q₀ (τ s) (τ (ref s)) (X.regularDirect s)
        (regularReturn π w Y (ref s)) := by
  obtain ⟨a, ha⟩ := X.compact_in_chamber μ Y b
  obtain ⟨u, hu⟩ := X.presentation.integral
  obtain ⟨v, hv⟩ := Y.presentation.integral
  refine ⟨max a (max u v), fun s hs hx hy => ?_⟩
  have ht := hs.mono (le_max_right _ _)
  have hj := (hu _ (ht.mono (le_max_left _ _))).1
  have hl := (hv (sp (ref s)) (ht.mono (le_max_right _ _)).reflected).1
  have h : IsCompactAdjoint K₀ μ b P₀ Q₀ (τ s) (τ (ref s))
      (X.balancedDirect s) (X.balancedOpposite Y s) :=
    (ha _ (hs.mono (le_max_left _ _))).scale (X.gammaProduct s)
  rw [X.balancedDirect_eq hj hx, X.balancedOpposite_eq Y hπ,
    chamberReturn_regular Y hl hy] at h
  exact h

private theorem regular_adjoint_line (b : InvariantPositiveForm (τ 0))
    {d : Fin B.length → ℂ} (hd : Positive w d) (hr : ∀ i, conj (d i) = d i) :
    ∃ a : ℂ, ∃ᶠ z in 𝓝[≠] a, IsCompactAdjoint K₀ μ b P₀ Q₀
      (τ (parameter d z)) (τ (parameter d (-conj z))) (X.regularDirect (parameter d z))
        (regularReturn π w Y (parameter d (-conj z))) := by
  obtain ⟨c, hc⟩ := X.regular_adjoint_chamber Y hπ μ b
  obtain ⟨a, ha⟩ := hd.chamber c
  have h0 : parameter d 0 = 0 := funext fun i => mul_zero (d i)
  have hj := X.regular_on_curve (r := parameter d) (fun z _ => analyticAt_parameter d z) h0 a
  have ht : Tendsto (fun z : ℂ => -conj z) (𝓝[≠] a) (𝓝[≠] (-conj a)) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨(Complex.continuous_conj.neg.tendsto a).mono_left nhdsWithin_le_nhds, ?_⟩
    filter_upwards [self_mem_nhdsWithin] with z hz
    exact fun h => hz ((starRingEnd ℂ).injective (neg_injective h))
  have hs : AnalyticOnNhd ℂ (fun z => sp (parameter d z)) Set.univ :=
    fun z _ => ((permutedParameterCLM w).analyticAt _).comp (analyticAt_parameter d z)
  have hl := ht.eventually (Y.regular_on_curve hs (by rw [h0]; rfl) _)
  refine ⟨a, Eventually.frequently ?_⟩
  filter_upwards [ha, hj, hl] with z hz hx hy
  have he : parameter d (-conj z) = ref (parameter d z) := by
    funext i
    simp only [parameter, map_mul, hr, mul_neg]
  rw [he] at hy ⊢
  exact hc _ hz hx hy

/-- The two inverse values are adjoint for every invariant positive form
on the inducing blocks and every ambient measure as above. -/
theorem regular_adjoint_zero (b : InvariantPositiveForm (τ 0)) :
    IsCompactAdjoint K₀ μ b P₀ Q₀ (τ 0) (τ 0) (X.regularDirect 0) (regularReturn π w Y 0) := by
  let d := descending B.length
  let r := parameter d
  have h0 : r 0 = 0 := funext fun i => mul_zero (d i)
  have ha : AnalyticOnNhd ℂ r Set.univ := fun z _ => analyticAt_parameter d z
  have hj := X.regularDirect_meromorphic hπ ha h0
  have hl := regularReturn_meromorphic (π := π) (w := w) Y hπ ha h0
  have aj := LeviParabolic.HolomorphicEntryAt.comp_parameter (J := X.regularDirect) (π := τ)
    (P := P₀) (Q := Q₀) (K := K₀)
    (r := r) (t := 0) (by rw [h0]; exact X.regularDirect_holomorphic hπ) (ha 0 trivial)
    standard_extensions (standard_height F B).iwasawa
  have al := LeviParabolic.HolomorphicEntryAt.comp_parameter (J := regularReturn π w Y) (π := τ)
    (P := Q₀) (Q := P₀) (K := K₀)
    (r := r) (t := 0) (by rw [h0]; exact regularReturn_holomorphic Y hπ) (ha 0 trivial)
    target_extensions (target_height F B w).iwasawa
  obtain ⟨a, h⟩ := X.regular_adjoint_line Y hπ μ b (descending_positive w) (by simp [descending])
  have hv := IsCompactAdjoint.specialize (P := P₀) (Q := Q₀) (K := K₀) (μ := μ)
    (π := fun z => τ (r z)) (J := fun z => X.regularDirect (r z))
    (L := fun z => regularReturn π w Y (r z)) (standard_height F B).compact b
    ((standard_extensions (π := π)).pullback r)
    ((target_extensions (π := π) (w := w)).pullback r) hj hl aj al h
  change IsCompactAdjoint K₀ μ b P₀ Q₀ (τ (r 0)) (τ (r 0)) (X.regularDirect (r 0))
    (regularReturn π w Y (r 0)) at hv
  rw [h0] at hv
  exact hv

theorem regular_isometry (b : InvariantPositiveForm (τ 0))
    (f g : (P₀).toParabolic.sections (τ 0)) :
    ∫ k in (K₀ : Set _), b.inner ((Q₀).toParabolic.eval _ (X.regularDirect 0 f) k)
      ((Q₀).toParabolic.eval _ (X.regularDirect 0 g) k) ∂μ =
    ∫ k in (K₀ : Set _), b.inner ((P₀).toParabolic.eval _ f k)
      ((P₀).toParabolic.eval _ g k) ∂μ := by
  obtain ⟨Y, _⟩ := exists_of_tempered.{u,v} (B := A₀) (π := π') ν w⁻¹ (fun i => hπ (w⁻¹ i))
  have h := X.regular_adjoint_zero Y hπ μ b f (X.regularDirect 0 g)
  rw [X.regularReturn_left Y hπ g] at h
  exact h

end BlockLine.Operators
end Langlands.Endoscopy.GenericIntertwining
