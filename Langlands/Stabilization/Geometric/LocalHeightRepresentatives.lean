import Langlands.Stabilization.Local.OrbitalExtension
import Langlands.Endoscopy.SimultaneousTransferQuotient

/-! # Representatives of almost compact orbital classes with height support -/

noncomputable section
open Set
open Langlands.HarmonicAnalysis Langlands.HarishChandraSchwartz
open Langlands.Endoscopy.SimultaneousTransfer
open Langlands.Stabilization.Local Langlands.Stabilization.Local.HeightChart

set_option autoImplicit false

universe u v w r

namespace Langlands.Stabilization.Geometric

variable {M : Type u} [Group M] [TopologicalSpace M] {B : Type v} [AddCommGroup B]

/-- The height is invariant under the kernel of the chart on both sides. -/
theorem height_mul_mul_of_mem_kernel (D : HeightChart M B) {k l : M} (hk : k ∈ D.kernel)
    (hl : l ∈ D.kernel) (g : M) : D.height (k * g * l) = D.height g := by
  have hk' : D.linear (Additive.ofMul k) = 0 := hk
  have hl' : D.linear (Additive.ofMul l) = 0 := hl
  simp only [height, ofMul_mul, map_add, hk', hl', zero_add, add_zero]

variable [IsTopologicalGroup M] [T2Space M] [LocallyCompactSpace M] [TotallyDisconnectedSpace M]

/-- Multiplication by any function of the height preserves almost compact tests. -/
theorem cut_mem_ac (D : HeightChart M B) (b : B → ℂ) (φ : D.ac) : D.cut b φ.val ∈ D.ac := by
  obtain ⟨⟨K₀, hK₀⟩, hsl⟩ := φ.property
  let K : CompactOpenSubgroup M :=
    ⟨K₀.1 ⊓ D.kernel, by rw [OpenSubgroup.coe_inf]; exact K₀.2.inter_right D.kernel.isClosed⟩
  refine ⟨⟨K, fun k hk l hl g => ?_⟩, fun y => ?_⟩
  · have hk' : k ∈ K₀.1 ∧ k ∈ D.kernel := hk
    have hl' : l ∈ K₀.1 ∧ l ∈ D.kernel := hl
    change b (D.height (k * g * l)) * φ.val (k * g * l) = b (D.height g) * φ.val g
    rw [height_mul_mul_of_mem_kernel D hk'.2 hl'.2, hK₀ k hk'.1 l hl'.1 g]
  · have e : D.cut (point y) (D.cut b φ.val) = b y • D.cut (point y) φ.val := by
      funext g
      change point y (D.height g) * (b (D.height g) * φ.val g) =
        b y * (point y (D.height g) * φ.val g)
      by_cases hg : D.height g = y
      · rw [hg]
        ring
      · simp [point, hg]
    rw [e]
    exact Submodule.smul_mem _ _ (hsl y)

/-- An almost compact test multiplied by a function of its height. -/
def acCut (D : HeightChart M B) (b : B → ℂ) (φ : D.ac) : D.ac :=
  ⟨D.cut b φ.val, cut_mem_ac D b φ⟩

theorem slice_acCut (D : HeightChart M B) (b : B → ℂ) (φ : D.ac) (y : B) :
    D.slice y (acCut D b φ) = b y • D.slice y φ := by
  apply Subtype.ext
  funext g
  change point y (D.height g) * (b (D.height g) * φ.val g) =
    b y * (point y (D.height g) * φ.val g)
  by_cases hg : D.height g = y
  · rw [hg]
    ring
  · simp [point, hg]

/-- On each height fibre an almost compact test vanishes outside a compact set. -/
theorem exists_isCompact_heightFibre (D : HeightChart M B) (φ : D.ac) (y : B) :
    ∃ K : Set M, IsCompact K ∧ ∀ g, D.height g = y → φ.val g ≠ 0 → g ∈ K := by
  refine ⟨tsupport (D.cut (point y) φ.val), (φ.property.2 y).2, fun g hg h0 =>
    subset_tsupport _ ?_⟩
  change point y (D.height g) * φ.val g ≠ 0
  simpa [point, hg] using h0

variable {D : HeightChart M B} {ι : Type w}

/-- Multiplying a test by a function of height multiplies each orbital value by the value
of that function at the height of the orbit. -/
theorem eval_classOf_acCut (O : OrbitalChart D ι) (b : B → ℂ) (φ : D.ac) (i : ι) :
    O.almost.eval i (O.almost.classOf (acCut D b φ)) =
      b (O.ht i) * O.almost.eval i (O.almost.classOf φ) := by
  change O.value i (D.slice (O.ht i) (acCut D b φ)) =
    b (O.ht i) * O.value i (D.slice (O.ht i) φ)
  rw [slice_acCut, map_smul, smul_eq_mul]

/-- An almost compact orbital class whose orbital values vanish off a set of heights `T`
has an almost compact representative supported in heights in `T`. -/
theorem exists_representative_heightSupport (O : OrbitalChart D ι) (x : O.almost.Q)
    (T : Set B) (hx : ∀ i, O.ht i ∉ T → O.almost.eval i x = 0) :
    ∃ φ : D.ac, O.almost.classOf φ = x ∧ ∀ g, φ.val g ≠ 0 → D.height g ∈ T := by
  obtain ⟨ψ, hψ⟩ : ∃ ψ, O.almost.classOf ψ = x := Submodule.mkQ_surjective _ x
  subst hψ
  refine ⟨acCut D (T.indicator 1) ψ, (orbitalQuotient O.almost).2 _ _ fun i => ?_,
    fun g hg => ?_⟩
  · rw [eval_classOf_acCut]
    by_cases h : O.ht i ∈ T
    · rw [Set.indicator_of_mem h, Pi.one_apply, one_mul]
    · rw [Set.indicator_of_notMem h, zero_mul]
      exact (hx i h).symm
  · by_contra h
    apply hg
    change T.indicator 1 (D.height g) * ψ.val g = 0
    rw [Set.indicator_of_notMem h, zero_mul]

/-- Representatives with an ambient height bound. Let `proj` send the height of the Levi
group to the ambient height. If the orbital values of `x` vanish at every orbit whose
ambient height lies outside `S`, then `x` has a representative with one level of
smoothness, compact support on every height fibre, and ambient height in `S` throughout
its support. -/
theorem exists_representative_ambientHeight (O : OrbitalChart D ι) {A : Type r}
    (proj : B → A) (S : Set A) (x : O.almost.Q)
    (hx : ∀ i, proj (O.ht i) ∉ S → O.almost.eval i x = 0) :
    ∃ φ : D.ac, O.almost.classOf φ = x ∧
      (∃ K : CompactOpenSubgroup M, IsBiInvariant K.toSubgroup φ.val) ∧
      (∀ y, ∃ K : Set M, IsCompact K ∧ ∀ g, D.height g = y → φ.val g ≠ 0 → g ∈ K) ∧
      ∀ g, φ.val g ≠ 0 → proj (D.height g) ∈ S := by
  obtain ⟨φ, hφ, hsupp⟩ := exists_representative_heightSupport O x (proj ⁻¹' S) hx
  exact ⟨φ, hφ, φ.property.1, exists_isCompact_heightFibre D φ, hsupp⟩

end Langlands.Stabilization.Geometric
