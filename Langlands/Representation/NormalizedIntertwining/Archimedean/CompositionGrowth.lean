import Langlands.Representation.NormalizedIntertwining.Archimedean.AdjacentPresentation
import Langlands.Representation.NormalizedIntertwining.Archimedean.PrincipalSeriesCompactPicture
import Langlands.Representation.NormalizedIntertwining.Archimedean.CompositionEvaluation
import Langlands.Representation.NormalizedIntertwining.Archimedean.CompactRestriction
import Langlands.Representation.NormalizedIntertwining.Archimedean.PresentationCompositionInputs
import Langlands.Global.ArchimedeanBlockCompactLevi
import Langlands.Group.ClosedPolarCompact

/-!
# One growth exponent for the `K`-finite functions of a block induction

If one exponent bounds the growth of all `K`-finite functions of each irreducible admissible
block, then one exponent `c₀` bounds all `K`-finite functions `f` of a block induction
`I(π, s)`: `|f(m u k)| ≤ C_f |χ_s(m)| ‖m‖_H^{c₀}`.
-/

noncomputable section

open scoped Manifold ContDiff Matrix.Norms.Operator NNReal TensorProduct
open MeasureTheory

set_option backward.isDefEq.respectTransparency false

attribute [local instance 100] LieRing.ofAssociativeRing

namespace Langlands.NormalizedIntertwining.Archimedean

open Langlands.GeneralLinear Langlands.Archimedean Langlands.HarmonicAnalysis

/-! ### Partial evaluation -/

/-- Evaluation of a function of several variables with all coordinates but the `i`-th fixed to
those of `m`. -/
def partialEval {ι : Type*} [DecidableEq ι] {X : ι → Type*} (i : ι) (m : ∀ j, X j) :
    ((∀ j, X j) → ℂ) →ₗ[ℂ] (X i → ℂ) where
  toFun φ x := φ (Function.update m i x)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem partialEval_apply {ι : Type*} [DecidableEq ι] {X : ι → Type*} (i : ι) (m : ∀ j, X j)
    (φ : (∀ j, X j) → ℂ) (x : X i) : partialEval i m φ x = φ (Function.update m i x) := rfl

variable {F : Type} [RCLike F] {N : ℕ} {B : BlockShape N}

/-- A partial evaluation of a product of functions of the blocks is a multiple of the factor of
the free block. -/
theorem partialEval_product (v : ∀ i, Langlands.GeneralLinear (B.size i) F → ℂ)
    (i : Fin B.length) (m : B.Levi F) :
    partialEval i m (fun m : B.Levi F => ∏ j, v j (m j)) =
      (∏ j ∈ Finset.univ.erase i, v j (m j)) • v i := by
  funext x
  rw [partialEval_apply, Pi.smul_apply, smul_eq_mul,
    ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i), Function.update_self,
    mul_comm (v i x)]
  congr 1
  refine Finset.prod_congr rfl fun j hj => ?_
  rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]

/-- The partial evaluations of a function of `π_1 ⊗ ⋯ ⊗ π_m` in one block lie in one
finite-dimensional subspace of the space of that block. -/
theorem exists_partialEval_le (π : Blocks F B) (i : Fin B.length) {φ : B.Levi F → ℂ}
    (hφ : φ ∈ leviProduct π) :
    ∃ E : Submodule ℂ (Langlands.GeneralLinear (B.size i) F → ℂ), FiniteDimensional ℂ E ∧
      E ≤ (π i).space ∧ ∀ m, partialEval i m φ ∈ E := by
  induction hφ using Submodule.span_induction with
  | mem φ hφ =>
    obtain ⟨v, rfl⟩ := hφ
    refine ⟨ℂ ∙ (v i : Langlands.GeneralLinear (B.size i) F → ℂ), inferInstance,
      (Submodule.span_singleton_le_iff_mem _ _).mpr (v i).2, fun m => ?_⟩
    rw [partialEval_product (fun j => (v j : Langlands.GeneralLinear (B.size j) F → ℂ))]
    exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)
  | zero => exact ⟨⊥, inferInstance, bot_le, fun m => by rw [map_zero]; exact zero_mem _⟩
  | add φ ψ _ _ hφ hψ =>
    obtain ⟨E₁, h₁, hE₁, hφ⟩ := hφ
    obtain ⟨E₂, h₂, hE₂, hψ⟩ := hψ
    exact ⟨E₁ ⊔ E₂, inferInstance, sup_le hE₁ hE₂, fun m => by
      rw [map_add]; exact Submodule.add_mem_sup (hφ m) (hψ m)⟩
  | smul c φ _ hφ =>
    obtain ⟨E, hE, hEle, hφ⟩ := hφ
    exact ⟨E, hE, hEle, fun m => by rw [map_smul]; exact E.smul_mem c (hφ m)⟩

/-- The partial evaluations in one block of all functions of a finite-dimensional subspace of
`π_1 ⊗ ⋯ ⊗ π_m` lie in one finite-dimensional subspace of the space of that block. -/
theorem exists_partialEval_le_of_finiteDimensional (π : Blocks F B) (i : Fin B.length)
    (V : Submodule ℂ (B.Levi F → ℂ)) [FiniteDimensional ℂ V] (hV : V ≤ leviProduct π) :
    ∃ E : Submodule ℂ (Langlands.GeneralLinear (B.size i) F → ℂ), FiniteDimensional ℂ E ∧
      E ≤ (π i).space ∧ ∀ φ ∈ V, ∀ m, partialEval i m φ ∈ E := by
  obtain ⟨T, hT⟩ := (Submodule.fg_iff_finiteDimensional V).mpr inferInstance
  have hTV : ∀ ψ ∈ T, ψ ∈ V := fun ψ hψ => by
    rw [← hT]
    exact Submodule.subset_span hψ
  choose E hEfin hEle hE using fun ψ : T => exists_partialEval_le π i (hV (hTV ψ ψ.2))
  refine ⟨Finset.univ.sup E, inferInstance, Finset.sup_le fun ψ _ => hEle ψ,
    fun φ hφ m => ?_⟩
  rw [← hT] at hφ
  induction hφ using Submodule.span_induction with
  | mem ψ hψ => exact Finset.le_sup (f := E) (Finset.mem_univ ⟨ψ, hψ⟩) (hE ⟨ψ, hψ⟩ m)
  | zero => rw [map_zero]; exact zero_mem _
  | add φ ψ _ _ hφ hψ => rw [map_add]; exact add_mem hφ hψ
  | smul c φ _ hφ => rw [map_smul]; exact Submodule.smul_mem _ c hφ

/-! ### Compact elements of the Levi -/

/-- The Levi element with one unitary block `k` and identity blocks elsewhere has unitary
blocks. -/
theorem update_one_mem_unitaryCompact (i : Fin B.length) {k : Langlands.GeneralLinear (B.size i) F}
    (hk : k ∈ unitaryCompact F (B.size i)) (j : Fin B.length) :
    (Function.update (1 : B.Levi F) i k) j ∈ unitaryCompact F (B.size j) := by
  by_cases h : j = i
  · subst h
    rw [Function.update_self]
    exact hk
  · rw [Function.update_of_ne h]
    exact (unitaryCompact F (B.size j)).one_mem

/-! ### Heights of block diagonal matrices -/

/-- The operator norm of a block is at most that of the block diagonal matrix. -/
theorem norm_block_le_norm_leviEmbedding (m : B.Levi F) (i : Fin B.length) :
    ‖((m i : Langlands.GeneralLinear (B.size i) F) :
        Matrix (Fin (B.size i)) (Fin (B.size i)) F)‖ ≤
      ‖((B.leviEmbedding F m : Langlands.GeneralLinear N F) : Matrix (Fin N) (Fin N) F)‖ := by
  rw [Matrix.linfty_opNorm_def, Matrix.linfty_opNorm_def, NNReal.coe_le_coe]
  refine Finset.sup_le fun a _ => ?_
  refine le_trans ?_ (Finset.le_sup (f := fun y => ∑ z,
    ‖((B.leviEmbedding F m : Langlands.GeneralLinear N F) : Matrix (Fin N) (Fin N) F) y z‖₊)
    (Finset.mem_univ (B.index i a)))
  calc ∑ b, ‖((m i : Langlands.GeneralLinear (B.size i) F) :
          Matrix (Fin (B.size i)) (Fin (B.size i)) F) a b‖₊
        = ∑ b, ‖((B.leviEmbedding F m : Langlands.GeneralLinear N F) :
            Matrix (Fin N) (Fin N) F) (B.index i a) (B.index i b)‖₊ := by
          simp only [B.leviEmbedding_apply_same]
    _ = ∑ z ∈ Finset.univ.map (B.index i), ‖((B.leviEmbedding F m :
            Langlands.GeneralLinear N F) : Matrix (Fin N) (Fin N) F) (B.index i a) z‖₊ := by
          rw [Finset.sum_map]
    _ ≤ _ := Finset.sum_le_sum_of_subset (Finset.subset_univ _)

/-- The height `max(1, ‖m_i‖, ‖m_i⁻¹‖)` of a block is at most that of the block diagonal
matrix. -/
theorem unitHeight_le_unitHeight_leviEmbedding (m : B.Levi F) (i : Fin B.length) :
    unitHeight (A := Matrix (Fin (B.size i)) (Fin (B.size i)) F) (m i) ≤
      unitHeight (A := Matrix (Fin N) (Fin N) F) (B.leviEmbedding F m) := by
  unfold unitHeight
  refine max_le_max le_rfl (max_le_max (norm_block_le_norm_leviEmbedding m i) ?_)
  have h := norm_block_le_norm_leviEmbedding m⁻¹ i
  rw [Pi.inv_apply, map_inv] at h
  exact h

/-- `∏_i ‖m_i‖_H^{r_i} ≤ ‖m‖_H^{∑ r_i}` for the block diagonal matrix `m`. -/
theorem prod_unitHeight_le (m : B.Levi F) (r : Fin B.length → ℕ) :
    ∏ i, unitHeight (A := Matrix (Fin (B.size i)) (Fin (B.size i)) F) (m i) ^ r i ≤
      unitHeight (A := Matrix (Fin N) (Fin N) F) (B.leviEmbedding F m) ^ (∑ i, r i) := by
  calc ∏ i, unitHeight (A := Matrix (Fin (B.size i)) (Fin (B.size i)) F) (m i) ^ r i
      ≤ ∏ i, unitHeight (A := Matrix (Fin N) (Fin N) F) (B.leviEmbedding F m) ^ r i :=
        Finset.prod_le_prod₀ (fun i _ => pow_nonneg (zero_le_one.trans (one_le_unitHeight _)) _)
          (fun i _ => pow_le_pow_left₀ (zero_le_one.trans (one_le_unitHeight _))
            (unitHeight_le_unitHeight_leviEmbedding m i) _)
    _ = _ := Finset.prod_pow_eq_pow_sum _ _ _

/-- `|χ_s(m)| = ∏_i |det m_i|_F^{Re s_i + ρ_i}`. -/
theorem norm_inducingCharacter (s : Fin B.length → ℂ) (m : B.Levi F) :
    ‖inducingCharacter B s m‖ =
      ∏ i, ((normalizedDeterminantAbs F (B.size i) (m i) : ℝ≥0ˣ) : ℝ) ^
        ((s i).re + blockHalfExponent B.size i) := by
  unfold inducingCharacter
  rw [norm_prod]
  refine Finset.prod_congr rfl fun i _ => ?_
  have hpos : (0 : ℝ) <
      (((normalizedDeterminantAbs F (B.size i) (m i) : ℝ≥0ˣ) : ℝ≥0) : ℝ) :=
    NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr (Units.ne_zero _))
  rw [Complex.norm_cpow_eq_rpow_re_of_pos hpos, Complex.add_re, Complex.ofReal_re]

/-! ### The compact picture of a `K`-finite function -/

/-- The compact picture at `k` is `m ↦ χ_s(m)⁻¹ f(m k)`. -/
theorem compactRestriction_apply' {π : Blocks F B} {s : Fin B.length → ℂ}
    (f : inducedKFinite π s) (k : unitaryCompact F N) (m : B.Levi F) :
    compactRestriction f k m =
      (inducingCharacter B s m)⁻¹ * f.1 (B.leviEmbedding F m * (k : Langlands.GeneralLinear N F)) :=
  rfl

/-- The linear map `h ↦ (m ↦ χ_s(m)⁻¹ h(m))` from functions on `GL_N(F)` to functions on the
block Levi, `m` read through the block diagonal embedding. -/
def leviSlice (s : Fin B.length → ℂ) :
    (Langlands.GeneralLinear N F → ℂ) →ₗ[ℂ] (B.Levi F → ℂ) where
  toFun h m := (inducingCharacter B s m)⁻¹ * h (B.leviEmbedding F m)
  map_add' _ _ := by
    funext m
    simp only [Pi.add_apply, mul_add]
  map_smul' c h := by
    funext m
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    ring

/-- The compact picture of a `K`-finite function of `I(π, s)` takes its values in a
finite-dimensional subspace of `π_1 ⊗ ⋯ ⊗ π_m`. -/
theorem exists_compactRestriction_le {π : Blocks F B} {s : Fin B.length → ℂ}
    (f : inducedKFinite π s) :
    ∃ V : Submodule ℂ (B.Levi F → ℂ), FiniteDimensional ℂ V ∧ V ≤ leviProduct π ∧
      ∀ k, compactRestriction f k ∈ V := by
  have hW := (mem_kFiniteVectors_iff _ _ _).mp f.2.2
  refine ⟨(Submodule.span ℂ (Set.range fun k : unitaryCompact F N =>
      Whittaker.rightTranslation ℂ (Langlands.GeneralLinear N F)
        (k : Langlands.GeneralLinear N F) f.1)).map (leviSlice s), inferInstance, ?_,
      fun k => Submodule.mem_map_of_mem (Submodule.subset_span (Set.mem_range_self k))⟩
  rw [Submodule.map_span_le]
  rintro _ ⟨k, rfl⟩
  exact (f.2.1.2 []).2 k

/-- Right translation by a compact element `k₁` of the `i`-th block of a partial evaluation of
the compact picture is a partial evaluation of the compact picture at `L(1, …, k₁, …, 1) k`. -/
theorem rightTranslation_partialEval_compactRestriction {π : Blocks F B}
    {s : Fin B.length → ℂ} (f : inducedKFinite π s) (i : Fin B.length) (m : B.Levi F)
    (k : unitaryCompact F N) (k₁ : unitaryCompact F (B.size i)) :
    Whittaker.rightTranslation ℂ (Langlands.GeneralLinear (B.size i) F)
        (k₁ : Langlands.GeneralLinear (B.size i) F)
        (partialEval i m (compactRestriction f k)) =
      partialEval i m (compactRestriction f
        ⟨B.leviEmbedding F (Function.update 1 i (k₁ : Langlands.GeneralLinear (B.size i) F)) *
            (k : Langlands.GeneralLinear N F),
          mul_mem (PrincipalSeries.leviEmbedding_mem_unitaryCompact _
            (update_one_mem_unitaryCompact i k₁.2)) k.2⟩) := by
  funext x
  change partialEval i m (compactRestriction f k) (x * (k₁ : Langlands.GeneralLinear (B.size i) F)) = _
  rw [partialEval_apply, partialEval_apply, compactRestriction_apply',
    compactRestriction_apply']
  have hu : Function.update m i (x * (k₁ : Langlands.GeneralLinear (B.size i) F)) =
      Function.update m i x *
        Function.update (1 : B.Levi F) i (k₁ : Langlands.GeneralLinear (B.size i) F) := by
    rw [← Function.update_mul, mul_one]
  rw [hu, PrincipalSeries.inducingCharacter_mul_unitary s _ _ (update_one_mem_unitaryCompact i k₁.2), map_mul,
    mul_assoc]

/-- The partial evaluations in block `i` of the compact picture of a `K`-finite function of
`I(π, s)` span a finite-dimensional space of `K`-finite functions of `π_i`. -/
theorem exists_partialEval_compactRestriction_le {π : Blocks F B} {s : Fin B.length → ℂ}
    (f : inducedKFinite π s) (i : Fin B.length) :
    ∃ U : Submodule ℂ (Langlands.GeneralLinear (B.size i) F → ℂ), FiniteDimensional ℂ U ∧
      U ≤ (π i).KFinite ∧ ∀ k m, partialEval i m (compactRestriction f k) ∈ U := by
  obtain ⟨V, hVfin, hV, hfV⟩ := exists_compactRestriction_le f
  obtain ⟨E, hEfin, hEle, hE⟩ := exists_partialEval_le_of_finiteDimensional π i V hV
  let U : Submodule ℂ (Langlands.GeneralLinear (B.size i) F → ℂ) :=
    Submodule.span ℂ (Set.range fun p : unitaryCompact F N × B.Levi F =>
      partialEval i p.2 (compactRestriction f p.1))
  have hUE : U ≤ E := by
    rw [Submodule.span_le]
    rintro _ ⟨p, rfl⟩
    exact hE _ (hfV p.1) p.2
  have : FiniteDimensional ℂ U := Submodule.finiteDimensional_of_le hUE
  have hstable : ∀ (k₁ : unitaryCompact F (B.size i)), ∀ u ∈ U,
      Whittaker.rightTranslation ℂ (Langlands.GeneralLinear (B.size i) F)
        (k₁ : Langlands.GeneralLinear (B.size i) F) u ∈ U := by
    intro k₁ u hu
    induction hu using Submodule.span_induction with
    | mem u hu =>
      obtain ⟨p, rfl⟩ := hu
      rw [rightTranslation_partialEval_compactRestriction]
      exact Submodule.subset_span ⟨(_, p.2), rfl⟩
    | zero => rw [map_zero]; exact zero_mem _
    | add u v _ _ hu hv => rw [map_add]; exact add_mem hu hv
    | smul c u _ hu => rw [map_smul]; exact Submodule.smul_mem _ c hu
  refine ⟨U, inferInstance, fun u hu => ⟨hEle (hUE hu), ?_⟩,
    fun k m => Submodule.subset_span ⟨(k, m), rfl⟩⟩
  refine (mem_kFiniteVectors_iff _ _ _).mpr ?_
  refine Submodule.finiteDimensional_of_le (S₂ := U) (Submodule.span_le.mpr ?_)
  rintro _ ⟨k₁, rfl⟩
  exact hstable k₁ u hu

/-! ### One growth exponent -/

/-- If one exponent `r_i` bounds the growth of all `K`-finite functions of each block `π_i`,
then the compact picture of every `K`-finite function `f` of `I(π, s)` satisfies
`|(slice of f at k)(m)| ≤ C_f ∏_i ‖m_i‖_H^{r_i}`, the exponents independent of `s` and `f`. -/
theorem exists_slice_bound (hA : BlockUniformModerateGrowthFor F) (π : Blocks F B)
    (hπ : ∀ i, (π i).IsIrreducibleAdmissible) :
    ∃ r : Fin B.length → ℕ, ∀ (s : Fin B.length → ℂ) (f : inducedKFinite π s), ∃ C : ℝ,
      0 ≤ C ∧ ∀ (k : unitaryCompact F N) (m : B.Levi F), ‖compactRestriction f k m‖ ≤
        C * ∏ i, unitHeight (A := Matrix (Fin (B.size i)) (Fin (B.size i)) F) (m i) ^ r i := by
  choose r hr using fun i => hA _ (π i) (hπ i)
  refine ⟨r, fun s f => ?_⟩
  choose U hUfin hUle hU using fun i => exists_partialEval_compactRestriction_le f i
  let h : ∀ i, Langlands.GeneralLinear (B.size i) F → ℝ := fun i g =>
    unitHeight (A := Matrix (Fin (B.size i)) (Fin (B.size i)) F) g ^ r i
  have hh : ∀ i g, 0 ≤ h i g := fun i g =>
    pow_nonneg (zero_le_one.trans (one_le_unitHeight _)) _
  have hw : ∀ i, ∃ (n : ℕ) (p : Fin (n + 1) → Langlands.GeneralLinear (B.size i) F) (C : ℝ),
      0 ≤ C ∧ ∀ u ∈ U i, ∀ x, ‖u x‖ ≤ C * h i x * ∑ a, ‖u (p a)‖ := fun i =>
    have := hUfin i
    exists_weighted_bound (U i) (h i) (hh i) fun u hu => hr i u (hUle i hu)
  choose n p C hC0 hC using hw
  obtain ⟨K₀, hK₀⟩ := exists_product_bound
    (Set.range fun k : unitaryCompact F N => compactRestriction f k) h hh n p C (by
      rintro i _ ⟨k, rfl⟩ m x
      exact hC i _ (hU i k m) x)
  let P : (∀ i, Fin (n i + 1)) → B.Levi F := fun b i => p i (b i)
  have hf : Continuous f.1 := f.2.1.1.continuous
  have hcont : Continuous fun g : Langlands.GeneralLinear N F =>
      ∑ b, ‖(inducingCharacter B s (P b))⁻¹ * f.1 (B.leviEmbedding F (P b) * g)‖ :=
    continuous_finsetSum _ fun b _ =>
      (continuous_const.mul (hf.comp (continuous_const.mul continuous_id))).norm
  obtain ⟨M, hM⟩ :=
    (isCompact_unitaryCompact_set F N).exists_bound_of_continuousOn hcont.continuousOn
  refine ⟨max K₀ 0 * max M 0, mul_nonneg (le_max_right _ _) (le_max_right _ _), fun k m => ?_⟩
  have hS : (∑ b, ‖compactRestriction f k (P b)‖) ≤ max M 0 := by
    have hk := hM k.1 k.2
    rw [Real.norm_of_nonneg (Finset.sum_nonneg fun _ _ => norm_nonneg _)] at hk
    exact hk.trans (le_max_left _ _)
  have hP : 0 ≤ ∏ i, h i (m i) := Finset.prod_nonneg fun i _ => hh i (m i)
  calc ‖compactRestriction f k m‖
      ≤ K₀ * (∏ i, h i (m i)) * ∑ b, ‖compactRestriction f k (P b)‖ :=
        hK₀ _ ⟨k, rfl⟩ m
    _ ≤ max K₀ 0 * (∏ i, h i (m i)) * max M 0 :=
        mul_le_mul (mul_le_mul_of_nonneg_right (le_max_left _ _) hP) hS
          (Finset.sum_nonneg fun _ _ => norm_nonneg _) (mul_nonneg (le_max_right _ _) hP)
    _ = _ := by ring

/-- If one exponent bounds the growth of all `K`-finite functions of each irreducible
admissible block `π_i`, then one exponent `c₀` bounds all `K`-finite functions of `I(π, s)`
for all `s`: `|f(m u k)| ≤ C_f ∏_i |det m_i|^{Re s_i + ρ_i} ‖m‖_H^{c₀}`. -/
theorem exists_uniform_inducedGrowth (hA : BlockUniformModerateGrowthFor F) (π : Blocks F B)
    (hπ : ∀ i, (π i).IsIrreducibleAdmissible) :
    ∃ c₀ : ℝ, ∀ (s : Fin B.length → ℂ) (f : inducedKFinite π s), ∃ C : ℝ, 0 ≤ C ∧
      ∀ (m : B.Levi F) (u : Langlands.GeneralLinear N F), u ∈ B.unipotentSubgroup F →
        ∀ k ∈ unitaryCompact F N,
          ‖f.1 (B.leviEmbedding F m * u * k)‖ ≤
            C * ((∏ i, ((normalizedDeterminantAbs F (B.size i) (m i) : ℝ≥0ˣ) : ℝ) ^
                ((s i).re + blockHalfExponent B.size i)) *
              unitHeight (A := Matrix (Fin N) (Fin N) F) (B.leviEmbedding F m) ^ c₀) := by
  obtain ⟨r, hr⟩ := exists_slice_bound hA π hπ
  refine ⟨((∑ i, r i : ℕ) : ℝ), fun s f => ?_⟩
  obtain ⟨C, hC0, hC⟩ := hr s f
  refine ⟨C, hC0, fun m u hu k hk => ?_⟩
  obtain ⟨h, hh, rfl⟩ := hu
  have hq := apply_parabolic_mul_unitary f (B.leviInParabolic F m * h) ⟨k, hk⟩
  have hproj : B.leviProjection F (B.leviInParabolic F m * h) = m := by
    rw [map_mul, B.leviProjection_section, (MonoidHom.mem_ker).mp hh, mul_one]
  rw [hproj] at hq
  have heq : B.leviEmbedding F m * (B.parabolic F).subtype h * k =
      ((B.leviInParabolic F m * h : B.parabolic F) : Langlands.GeneralLinear N F) * k := rfl
  have hP : 0 ≤ ∏ i, ((normalizedDeterminantAbs F (B.size i) (m i) : ℝ≥0ˣ) : ℝ) ^
      ((s i).re + blockHalfExponent B.size i) :=
    Finset.prod_nonneg fun i _ => Real.rpow_nonneg (NNReal.coe_nonneg _) _
  rw [heq, hq, norm_mul, norm_inducingCharacter, Real.rpow_natCast]
  calc _ ≤ (∏ i, ((normalizedDeterminantAbs F (B.size i) (m i) : ℝ≥0ˣ) : ℝ) ^
          ((s i).re + blockHalfExponent B.size i)) *
        (C * unitHeight (A := Matrix (Fin N) (Fin N) F) (B.leviEmbedding F m) ^ (∑ i, r i)) :=
        mul_le_mul_of_nonneg_left
          ((hC ⟨k, hk⟩ m).trans (mul_le_mul_of_nonneg_left (prod_unitHeight_le m r) hC0)) hP
    _ = _ := by ring

end Langlands.NormalizedIntertwining.Archimedean
