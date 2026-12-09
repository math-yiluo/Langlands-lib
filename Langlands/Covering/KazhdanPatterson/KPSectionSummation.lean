import Langlands.Covering.GenuineArchimedeanSeries
import Langlands.Covering.KazhdanPatterson.KPNormalizedFlatEvaluation
import Mathlib.Analysis.Normed.Lp.lpSpace

/-!
# Absolutely summable combinations of fixed-level sections

For a family of sections with a common finite level and compact-uniform bounds on
every archimedean derivative, summing with coefficients in `ℓ¹` gives a linear
map into the section space with continuous point evaluations.
-/

noncomputable section

set_option autoImplicit false

namespace Langlands.KazhdanPatterson

open Set Filter Metric _root_.MeasureTheory
open Langlands.Analysis.HolomorphicFamily Langlands.Global Langlands.GeneralLinear NumberField
open Langlands.Covering.GenuineAutomorphic NormalizedIntertwiningOperator
open NormalizedTwoCocycle.Extension (projection)
open scoped _root_.Topology

attribute [local instance] trivialCoefficientAction

universe u v

variable {K : Type u} [Field K] [NumberField K] {n : ℕ} [NeZero n] {r : ℕ} {A : Type v}
  [CommGroup A]
  {D : RestrictedProductCocycleData (adelicTameLinearLevel (kpNumberFieldIntegralRings (K := K))
    (kpNumberFieldTamePlaces (K := K) n) r) A} {c : ℤ}
  [∀ v, TopologicalSpace (D.localCocycle v).Extension]
  [∀ v, IsTopologicalGroup (D.localCocycle v).Extension]
  {hOpen : ∀ᶠ v in cofinite, IsOpen (D.liftedLevel v : Set (D.localCocycle v).Extension)}
  {hπ : ∀ v, IsLocalHomeomorph (projection (D.localCocycle v))}
  {hA : ∀ a : A, a ^ n = 1} {σ : RationalGL K r →* D.cocycle.Extension}
  {hσ : ∀ γ, kpNumberFieldAdelicProjection D (σ γ) = AdelicGL.rational K r γ}
  {ω : kpPowerCenterPreimage D c →* ℂˣ} {ι : Type*}

local notation "E" => D.cocycle.Extension
local notation "P" => kpNumberFieldAdelicProjection D
local notation "S" => kpEisensteinSections D c σ hOpen hπ hA hσ
local notation "L1" => lp (fun _ : ι => ℂ) 1

/-- A family of sections is uniformly bounded in each compact-set derivative
seminorm and is invariant under a common finite level. -/
def IsKPBoundedSectionFamily (f : ι → S ω) : Prop :=
  letI := D.adelicTopology
  (∀ᶠ k in 𝓝 (1 : E), AdelicGL.infinite K r (P k) = 1 → ∀ i g, (f i).val (g * k) = (f i).val g) ∧
  ∀ (T : ArchimedeanGL.EnvelopingAlgebra K r) (C : Set E), IsCompact C →
    ∃ B : ℝ, 0 ≤ B ∧ ∀ i g, g ∈ C → ‖envelopingDerivative P T (f i).val g‖ ≤ B

private theorem bounded_section_values {f : ι → S ω} (hf : IsKPBoundedSectionFamily f) :
    letI := D.adelicTopology
    ∀ C : Set E, IsCompact C → ∃ B : ℝ, 0 ≤ B ∧ ∀ i g, g ∈ C → ‖(f i).val g‖ ≤ B := by
  let := D.adelicTopology
  have hp := (kpNumberFieldAdelicProjection_isLocalHomeomorph D hOpen hπ).isOpenMap
  intro C hC
  obtain ⟨B, hB, hbound⟩ := hf.2 1 C hC
  refine ⟨B, hB, fun i g hg => ?_⟩
  obtain ⟨h, hh⟩ := (f i).2.1.2.1 g
  have heq : (f i).val g = h.val (1 : InfiniteAdelicGL K r) := by
    simpa only [mul_one] using (mem_of_mem_nhds hh) 1 (by rw [map_one, map_one])
  have hb := hbound i g hg
  rwa [envelopingDerivative_eq_of_slice hp 1 hh, ArchimedeanGL.envelopingAction_one, ← heq] at hb

private theorem summable_norm_smul_section {f : ι → S ω} (hf : IsKPBoundedSectionFamily f)
    (a : L1) (g : E) : Summable (fun i => ‖a i * (f i).val g‖) := by
  let := D.adelicTopology
  obtain ⟨B, _, hB⟩ := bounded_section_values hf {g} isCompact_singleton
  have ha : HasSum (fun i => ‖a i‖) ‖a‖ := by simpa using lp.hasSum_norm (p := 1) (by simp) a
  refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun i => ?_) (ha.mul_right B).summable
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_left (hB i g (mem_singleton g)) (norm_nonneg _)

private theorem tsum_mem_sections {f : ι → S ω} (hf : IsKPBoundedSectionFamily f) (a : L1) :
    (fun g => ∑' i, a i * (f i).val g) ∈ S ω := by
  let := D.adelicTopology
  let pLocal := kpNumberFieldAdelicProjection_isLocalHomeomorph D hOpen hπ
  let := D.adelic_isTopologicalGroup hOpen
  let : WeaklyLocallyCompactSpace E := weaklyLocallyCompactSpace_of_isLocalHomeomorph pLocal
  let F (i : ι) := a i • (f i).val
  have ha : HasSum (fun i => ‖a i‖) ‖a‖ := by simpa using lp.hasSum_norm (p := 1) (by simp) a
  have hsum (C : Set E) (hC : IsCompact C) : ∃ b : ι → ℝ, Summable b ∧
      ∀ i g, g ∈ C → ‖F i g‖ ≤ b i := by
    obtain ⟨B, _, hB⟩ := bounded_section_values hf C hC
    refine ⟨_, (ha.mul_right B).summable, fun i g hg => ?_⟩
    exact (norm_mul _ _).trans_le (mul_le_mul_of_nonneg_left (hB i g hg) (norm_nonneg _))
  have hcont : Continuous fun g => ∑' i, F i g := by
    apply TendstoLocallyUniformly.continuous
      (F := fun T : Finset ι => fun g => ∑ i ∈ T, F i g) (p := atTop)
    · apply tendstoLocallyUniformly_of_forall_exists_nhds
      intro g
      obtain ⟨C, hC, hCg⟩ := exists_compact_mem_nhds g
      obtain ⟨b, hb, hbC⟩ := hsum C hC
      exact ⟨C, hCg, tendstoUniformlyOn_tsum hb hbC⟩
    · exact Frequently.of_forall fun T => continuous_finsetSum _ (fun i _ =>
        ((f i).2.1.1).const_smul (a i))
  have hArch : IsArchimedeanSmooth P (fun g => ∑' i, F i g) := by
    apply (archimedeanSmooth_tsum_envelopingDerivative F pLocal
      (fun i => ((f i).2.1.2.1).smul (a i)) ?_).1
    intro T C hC
    obtain ⟨B, _, hB⟩ := hf.2 T C hC
    refine ⟨_, (ha.mul_right B).summable, fun i g hg => ?_⟩
    rw [show F i = a i • (f i).val from rfl,
      envelopingDerivative_smul pLocal.isOpenMap T (a i) (f i).2.1.2.1,
      Pi.smul_apply, norm_smul]
    exact mul_le_mul_of_nonneg_left (hB i g hg) (norm_nonneg _)
  refine ⟨⟨hcont, hArch, ?_, ⟨?_, ?_⟩⟩, ?_⟩
  · filter_upwards [hf.1] with k hk
    intro hkinf g
    exact tsum_congr fun i => congrArg (fun z => a i * z) (hk hkinf i g)
  · intro m g
    have hcov (i : ι) := (f i).2.1.2.2.2.1 m g
    simp only [hcov, ← tsum_mul_left]
    exact tsum_congr fun i => by ring
  · intro b₁ b₂ hab y g
    exact tsum_congr fun i => congrArg (fun z => a i * z) ((f i).2.1.2.2.2.2 hab y g)
  · intro t g
    exact tsum_congr fun i => congrArg (fun z => a i * z) ((f i).2.2 t g)

/-- Take the pointwise absolutely summable linear combination of a bounded
family of sections of common level. -/
def kpSummableSectionMap {f : ι → S ω} (hf : IsKPBoundedSectionFamily f) : L1 →ₗ[ℂ] S ω where
  toFun a := ⟨fun g => ∑' i, a i * (f i).val g, tsum_mem_sections hf a⟩
  map_add' a b := by
    apply Subtype.ext
    funext g
    change (∑' i, (a i + b i) * (f i).val g) =
      (∑' i, a i * (f i).val g) + ∑' i, b i * (f i).val g
    simp only [add_mul]
    exact (summable_norm_smul_section hf a g).of_norm.tsum_add
      (summable_norm_smul_section hf b g).of_norm
  map_smul' c a := by
    apply Subtype.ext
    funext g
    change (∑' i, (c * a i) * (f i).val g) = c * ∑' i, a i * (f i).val g
    simp only [mul_assoc, tsum_mul_left]

@[simp]
theorem kpSummableSectionMap_single [DecidableEq ι] {f : ι → S ω}
    (hf : IsKPBoundedSectionFamily f) (i : ι) :
    kpSummableSectionMap hf (lp.single 1 i (1 : ℂ)) = f i := by
  apply Subtype.ext
  funext g
  change (∑' j, (lp.single 1 i (1 : ℂ) : L1) j * (f j).val g) = (f i).val g
  rw [tsum_eq_single i (fun j hj => by simp [Pi.single_eq_of_ne hj])]
  simp

/-- Each point evaluation of the summation map is bounded in the `ℓ¹` norm. -/
theorem continuous_kpSummableSectionMap_eval {f : ι → S ω} (hf : IsKPBoundedSectionFamily f) (g : E) :
    Continuous (fun a : L1 => (kpSummableSectionMap hf a).val g) := by
  let := D.adelicTopology
  obtain ⟨B, _, hB⟩ := bounded_section_values hf {g} isCompact_singleton
  let L : L1 →ₗ[ℂ] ℂ := (LinearMap.proj g).comp ((S ω).subtype.comp (kpSummableSectionMap hf))
  change Continuous L
  refine (L.mkContinuous B fun a => ?_).continuous
  have ha : HasSum (fun i => ‖a i‖) ‖a‖ := by simpa using lp.hasSum_norm (p := 1) (by simp) a
  have hle (i : ι) : ‖a i * (f i).val g‖ ≤ ‖a i‖ * B := by
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (hB i g (mem_singleton g)) (norm_nonneg _)
  have h := summable_norm_smul_section hf a g
  calc
    ‖L a‖ ≤ ∑' i, ‖a i * (f i).val g‖ := norm_tsum_le_tsum_norm h
    _ ≤ ∑' i, ‖a i‖ * B := h.tsum_le_tsum hle (ha.mul_right B).summable
    _ = B * ‖a‖ := (ha.mul_right B).tsum_eq.trans (mul_comm _ _)

variable [Finite A] {ε : A →* ℂˣ} {l : Fin r → ℝ}
  {μ : @Measure (Adeles K) (borel (Adeles K))}
  {N : Equiv.Perm (Fin r) → (D.cocycle.Extension → ℂ) → D.cocycle.Extension → ℂ}
  {χ : Fin r → Fin r → HeckeCharacter K} {Λ : Fin r → Fin r → ℂ → ℂ}

private abbrev sectionSummationStrip (n : ℕ) {r : ℕ} (l : Fin r → ℝ) : Set (Fin r → ℂ) :=
  {ν | ∀ i j : Fin r, i < j → (n : ℝ) * ((l j + (ν j).re) - (l i + (ν i).re)) < 1}

section

variable
    (hN : IsKPNormalizedIntertwiningFamily D c hOpen hπ hA σ hσ ε μ N)
    (hμ : IsCovolumeOneAdeleHaar μ)
    (hω : IsKPEisensteinCharacter D c σ ε ω) (hl : IsKPEisensteinExponent D c ω l)
    (hχ : ∀ i j, i ≠ j → IsKPRootPowerHeckeCharacter D c ω i j (χ i j))
    (hχinv : ∀ i j, i ≠ j → χ j i = (χ i j)⁻¹)
    (hΛ : ∀ i j, i ≠ j → (χ i j).IsCompletedLFunction (Λ i j))

include hN hμ hω hl hχ hχinv hΛ in
/-- Every fixed-level, compact-derivative bounded family of sections has
uniformly bounded normalized evaluations near any parameter inside the strip. -/
theorem norm_kpNormalizedFlatValue_le_of_boundedSectionFamily
    {f : ι → S ω} (hf : IsKPBoundedSectionFamily f) (w : Equiv.Perm (Fin r)) (g : E)
    {ν : Fin r → ℂ} (hν : ν ∈ sectionSummationStrip n l) :
    ∃ δ : ℝ, 0 < δ ∧ ∃ B : ℝ, 0 ≤ B ∧ ∀ s ∈ Metric.ball ν δ, s ∈ sectionSummationStrip n l →
      ∀ i : ι, ‖N w (flatBorelFamily P (f i).val s) g‖ ≤ B := by
  classical
  obtain ⟨δ, hδ, p, hp, hpL⟩ :=
    hN.hasLocalSeminormBound_flatValue hμ hω hl hχ hχinv hΛ (kpSummableSectionMap hf)
      (continuous_kpSummableSectionMap_eval hf) w g hν
  obtain ⟨t, C, _, hC⟩ := Seminorm.bound_of_continuous (norm_withSeminorms ℂ L1) p hp
  refine ⟨δ, hδ, C, C.coe_nonneg, fun s hs hstrip i => ?_⟩
  let e : L1 := lp.single 1 i (1 : ℂ)
  have hnorm : ‖e‖ = 1 := by
    rw [show e = lp.single 1 i (1 : ℂ) from rfl, lp.norm_single zero_lt_one, norm_one]
  have hle : t.sup (fun _ : Unit => normSeminorm ℂ L1) e ≤ 1 :=
    Seminorm.finset_sup_apply_le zero_le_one (fun _ _ => hnorm.le)
  have heval := hpL s hs e
  change ‖hN.flatValueEval hμ hω hl hχ hχinv hΛ w g s (kpSummableSectionMap hf e)‖ ≤ p e at heval
  rw [hN.flatValueEval_apply hμ hω hl hχ hχinv hΛ w g hstrip, kpSummableSectionMap_single] at heval
  exact heval.trans ((hC e).trans (mul_le_of_le_one_right C.coe_nonneg hle))

end

end Langlands.KazhdanPatterson
