import Langlands.Analysis.FiniteDimensionalInterpolation
import Langlands.Representation.NormalizedIntertwining.Archimedean.AdjacentPresentation
import Langlands.Representation.NormalizedIntertwining.Archimedean.BlockUniformGrowth
import Langlands.Representation.NormalizedIntertwining.Archimedean.IntertwiningMajorantIntegrabilityProof
import Langlands.Representation.NormalizedIntertwining.Archimedean.LeviTensor
import Langlands.Representation.NormalizedIntertwining.Archimedean.LeviTransfer
import Langlands.Representation.NormalizedIntertwining.Archimedean.LeviWeightBound
import Langlands.Representation.NormalizedIntertwining.Archimedean.SliceKFinite

/-! # Height bounds for compact-finite block sections -/

noncomputable section

open Set
open scoped Manifold ContDiff Matrix.Norms.Operator NNReal

namespace Langlands.NormalizedIntertwining.Archimedean

open Langlands.GeneralLinear Langlands.Archimedean LeviTensor

set_option backward.isDefEq.respectTransparency false

variable {F : Type} [RCLike F] {N : ℕ} {B : BlockShape N}

private theorem norm_leviComponent_le (m : B.Levi F) (i : Fin B.length) :
    ‖(m i).val‖ ≤ ‖(B.leviEmbedding F m).val‖ := by
  rw [Matrix.linfty_opNorm_def, Matrix.linfty_opNorm_def]
  apply NNReal.coe_le_coe.mpr
  apply Finset.sup_le
  intro a _
  refine le_trans ?_ (Finset.le_sup (f := fun b => ∑ c, ‖(B.leviEmbedding F m).val b c‖₊)
    (Finset.mem_univ (B.index i a)))
  refine Finset.sum_le_sum_of_injOn (B.index i) (B.index i).injective.injOn
    (Finset.subset_univ _) (fun b _ => ?_) (fun _ _ _ => zero_le)
  change ‖m i a b‖₊ ≤ ‖B.leviEmbedding F m (B.index i a) (B.index i b)‖₊
  rw [B.leviEmbedding_apply_same]

/-- Every Levi component has height bounded by the height of the block diagonal matrix. -/
theorem unitHeight_leviComponent_le (m : B.Levi F) (i : Fin B.length) :
    unitHeight (m i) ≤ unitHeight (B.leviEmbedding F m) := by
  unfold unitHeight
  refine max_le_max le_rfl (max_le_max (norm_leviComponent_le m i) ?_)
  rw [← map_inv]
  exact norm_leviComponent_le m⁻¹ i

private theorem leviSpan_heightBound
    (U : ∀ i : Fin B.length, Submodule ℂ (Langlands.GeneralLinear (B.size i) F → ℂ))
    (d : Fin B.length → ℝ) (hd : ∀ i, 0 ≤ d i)
    (hU : ∀ i v, v ∈ U i → ∃ C : ℝ, 0 ≤ C ∧ ∀ m, ‖v m‖ ≤ C * unitHeight m ^ d i)
    {φ : B.Levi F → ℂ} (hφ : φ ∈ leviSpan U) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ m, ‖φ m‖ ≤ C * unitHeight (B.leviEmbedding F m) ^ (∑ i, d i) := by
  induction hφ using Submodule.span_induction with
  | mem φ hφ =>
    obtain ⟨v, rfl⟩ := hφ
    choose C hC hbound using fun i => hU i (v i) (v i).2
    refine ⟨∏ i, C i, Finset.prod_nonneg fun i _ => hC i, fun m => ?_⟩
    rw [prodFun, norm_prod, Real.rpow_sum_of_pos (zero_lt_one.trans_le (one_le_unitHeight _)),
      ← Finset.prod_mul_distrib]
    refine Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun i _ => (hbound i (m i)).trans ?_
    exact mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (BlockUniformGrowth.unitHeight_nonneg _)
        (unitHeight_leviComponent_le m i) (hd i)) (hC i)
  | zero => exact ⟨0, le_rfl, by simp⟩
  | add φ ψ _ _ hφ hψ =>
    obtain ⟨C, hC, hφ⟩ := hφ
    obtain ⟨D, hD, hψ⟩ := hψ
    refine ⟨C + D, add_nonneg hC hD, fun m => ?_⟩
    rw [add_mul]
    exact (norm_add_le _ _).trans (add_le_add (hφ m) (hψ m))
  | smul z φ _ hφ =>
    obtain ⟨C, hC, hφ⟩ := hφ
    refine ⟨‖z‖ * C, mul_nonneg (norm_nonneg _) hC, fun m => ?_⟩
    rw [Pi.smul_apply, norm_smul, mul_assoc]
    exact mul_le_mul_of_nonneg_left (hφ m) (norm_nonneg _)

/-- The polynomial height estimate for compact slices is uniform in the compact variable. -/
theorem exists_uniform_slice_heightBound
    (s : Fin B.length → ℂ)
    (U : ∀ i : Fin B.length, Submodule ℂ (Langlands.GeneralLinear (B.size i) F → ℂ))
    (d : Fin B.length → ℝ) (hd : ∀ i, 0 ≤ d i)
    (hU : ∀ i v, v ∈ U i → ∃ C : ℝ, 0 ≤ C ∧ ∀ m, ‖v m‖ ≤ C * unitHeight m ^ d i)
    {f : Langlands.GeneralLinear N F → ℂ} (hf : Continuous f)
    (hK : f ∈ kFiniteVectors (Whittaker.rightTranslation ℂ (Langlands.GeneralLinear N F))
      (unitaryCompact F N))
    (hs : ∀ k ∈ unitaryCompact F N, slice B s f k ∈ leviSpan U) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ k ∈ unitaryCompact F N, ∀ m,
      ‖slice B s f k m‖ ≤ C * unitHeight (B.leviEmbedding F m) ^ (∑ i, d i) := by
  let S := Submodule.span ℂ (range fun k : unitaryCompact F N =>
    Whittaker.rightTranslation ℂ (Langlands.GeneralLinear N F) k.val f)
  let T := S.map (sliceLinear s 1)
  let : FiniteDimensional ℂ S := hK
  let : FiniteDimensional ℂ T := inferInstanceAs (FiniteDimensional ℂ (S.map (sliceLinear s 1)))
  have hS (k : unitaryCompact F N) : slice B s f k ∈ T := by
    rw [slice_eq_slice_rightTranslation]
    exact Submodule.mem_map_of_mem (Submodule.subset_span (mem_range_self k))
  have hT : T ≤ leviSpan U := by
    dsimp only [T, S]
    rw [Submodule.map_span]
    apply Submodule.span_le.mpr
    rintro _ ⟨_, ⟨k, rfl⟩, rfl⟩
    rw [sliceLinear_apply, ← slice_eq_slice_rightTranslation]
    exact hs k k.2
  obtain ⟨r, p, ℓ, hℓ, hinterp⟩ := Langlands.Analysis.exists_interpolation T
  choose C hC hℓbound using fun j => leviSpan_heightBound U d hd hU (hT (hℓ j))
  have hcoeff (j : Fin r) : ∃ D : ℝ, 0 ≤ D ∧ ∀ k ∈ unitaryCompact F N,
      ‖slice B s f k (p j)‖ ≤ D := by
    have hc : Continuous fun k => ‖slice B s f k (p j)‖ :=
      (continuous_const.mul (hf.comp (continuous_const.mul continuous_id))).norm
    obtain ⟨D, hD⟩ := ((isCompact_unitaryCompact_set F N).image hc).bddAbove
    exact ⟨max D 0, le_max_right _ _, fun k hk => (hD ⟨k, hk, rfl⟩).trans (le_max_left _ _)⟩
  choose D hD hcoeff using hcoeff
  refine ⟨∑ j, D j * C j, Finset.sum_nonneg fun j _ => mul_nonneg (hD j) (hC j),
    fun k hk m => ?_⟩
  rw [hinterp _ (hS ⟨k, hk⟩) m, Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
  rw [norm_mul, mul_assoc]
  exact mul_le_mul (hcoeff j k hk) (hℓbound j m) (norm_nonneg _) (hD j)

/-- The irreducible admissible block spaces have a common polynomial height exponent
for their compact-finite vectors. -/
theorem Block.exists_uniform_heightBound {n : ℕ} (π : Block F n)
    (hπ : π.IsIrreducibleAdmissible) :
    ∃ d : ℝ, 0 ≤ d ∧ ∀ v ∈ π.KFinite,
      ∃ C : ℝ, 0 ≤ C ∧ ∀ g, ‖v g‖ ≤ C * unitHeight g ^ d := by
  obtain ⟨d, hd⟩ := BlockUniformGrowth.exists_uniform_hasWordGrowth π hπ
  refine ⟨d, Nat.cast_nonneg _, fun v hv => ?_⟩
  simpa only [iteratedRightDerivative, List.foldr_nil, Real.rpow_natCast] using hd v hv []

private theorem normalizedDeterminantAbs_height_le {n : ℕ}
    (g : Langlands.GeneralLinear n F) {H : ℝ} (hH : unitHeight g ≤ H) :
    ((normalizedDeterminantAbs F n g : ℝ≥0ˣ) : ℝ) ≤
      (Fintype.card (Equiv.Perm (Fin n)) : ℝ) ^ Module.finrank ℝ F *
        H ^ (n * Module.finrank ℝ F) := by
  have hdet : ‖g.val.det‖ ≤ (Fintype.card (Equiv.Perm (Fin n)) : ℝ) * H ^ n := by
    rw [Matrix.det_apply]
    calc
      _ ≤ ∑ σ : Equiv.Perm (Fin n), ‖Equiv.Perm.sign σ • ∏ i, g.val (σ i) i‖ :=
        norm_sum_le _ _
      _ = ∑ σ : Equiv.Perm (Fin n), ‖∏ i, g.val (σ i) i‖ := by
        simp only [norm_units_zsmul]
      _ ≤ ∑ _σ : Equiv.Perm (Fin n), H ^ n := by
        refine Finset.sum_le_sum fun σ _ => ?_
        rw [norm_prod]
        simpa using Finset.prod_le_prod₀ (s := Finset.univ)
          (fun i _ => norm_nonneg (g.val (σ i) i)) (fun i _ =>
            (norm_entry_le_opNorm _ _ _).trans ((norm_val_le_unitHeight g).trans hH))
      _ = _ := by simp [nsmul_eq_mul]
  rw [normalizedDeterminantAbs_apply, pow_mul, ← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) hdet _

private theorem exists_uniform_inducingCharacter_bound (s : Fin B.length → ℂ) :
    ∃ C d : ℝ, 0 ≤ C ∧ 0 ≤ d ∧ ∀ m : B.Levi F,
      ‖inducingCharacter B s m‖ ≤ C * unitHeight (B.leviEmbedding F m) ^ d := by
  let D (i : Fin B.length) : ℝ :=
    (Fintype.card (Equiv.Perm (Fin (B.size i))) : ℝ) ^ Module.finrank ℝ F
  let e (i : Fin B.length) : ℕ := B.size i * Module.finrank ℝ F
  let a (i : Fin B.length) : ℝ := (s i + (blockHalfExponent B.size i : ℂ)).re
  have hD (i) : 0 < D i := by
    have hcard : 0 < Fintype.card (Equiv.Perm (Fin (B.size i))) := Fintype.card_pos
    exact pow_pos (Nat.cast_pos.mpr hcard) _
  refine ⟨∏ i, D i ^ |a i|, ∑ i, (e i : ℝ) * |a i|,
    Finset.prod_nonneg (fun i _ => Real.rpow_nonneg (hD i).le _),
    Finset.sum_nonneg (fun _ _ => mul_nonneg (Nat.cast_nonneg _) (abs_nonneg _)), fun m => ?_⟩
  let H := unitHeight (B.leviEmbedding F m)
  have hH : 0 < H := zero_lt_one.trans_le (one_le_unitHeight _)
  change ‖inducingCharacter B s m‖ ≤ _ * H ^ _
  rw [inducingCharacter, norm_prod, Real.rpow_sum_of_pos hH, ← Finset.prod_mul_distrib]
  refine Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun i _ => ?_
  let x : ℝ := (normalizedDeterminantAbs F (B.size i) (m i) : ℝ≥0ˣ)
  have hx : 0 < x := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr
    (normalizedDeterminantAbs F (B.size i) (m i)).ne_zero)
  have h₁ : x ≤ D i * H ^ e i :=
    normalizedDeterminantAbs_height_le (m i) (unitHeight_leviComponent_le m i)
  have h₂ : x⁻¹ ≤ D i * H ^ e i := by
    have hi : unitHeight (m i)⁻¹ ≤ H := by
      rw [unitHeight_inv]
      exact unitHeight_leviComponent_le m i
    simpa [x, map_inv, Units.val_inv_eq_inv_val] using
      normalizedDeterminantAbs_height_le (m i)⁻¹ hi
  rw [Complex.norm_cpow_eq_rpow_re_of_pos hx]
  change x ^ a i ≤ D i ^ |a i| * H ^ ((e i : ℝ) * |a i|)
  rw [Real.rpow_natCast_mul hH.le, ← Real.mul_rpow (hD i).le (pow_nonneg hH.le _),
    Real.rpow_def_of_pos hx, Real.rpow_def_of_pos (mul_pos (hD i) (pow_pos hH _))]
  apply Real.exp_le_exp.mpr
  calc
    Real.log x * a i ≤ |Real.log x * a i| := le_abs_self _
    _ = |Real.log x| * |a i| := abs_mul _ _
    _ ≤ _ := mul_le_mul_of_nonneg_right (abs_log_le_log_of_le hx h₁ h₂) (abs_nonneg _)

/-- For fixed inducing exponents, the compact-finite normalized induction from irreducible
admissible blocks has a common height exponent. The constant may depend on the section. -/
theorem exists_uniform_induced_heightBound (π : Blocks F B) (s : Fin B.length → ℂ)
    (hπ : ∀ i, (π i).IsIrreducibleAdmissible) :
    ∃ d : ℝ, 0 ≤ d ∧ ∀ f ∈ inducedKFinite π s,
      ∃ C : ℝ, 0 ≤ C ∧ ∀ g, ‖f g‖ ≤ C * unitHeight g ^ d := by
  choose d hd hb using fun i => (π i).exists_uniform_heightBound (hπ i)
  obtain ⟨D, e, hD, he, hχ⟩ := exists_uniform_inducingCharacter_bound (F := F) s
  let E := e + ∑ i, d i
  have hE : 0 ≤ E := add_nonneg he (Finset.sum_nonneg fun i _ => hd i)
  have hspan : kFiniteLeviProduct π = leviSpan (fun i => (π i).KFinite) := by
    unfold kFiniteLeviProduct leviSpan
    congr 1
    ext φ
    exact exists_congr fun _ => eq_comm
  refine ⟨E, hE, fun f hf => ?_⟩
  let v : inducedKFinite π s := ⟨f, hf⟩
  obtain ⟨C, hC, hCbound⟩ := exists_uniform_slice_heightBound s
    (fun i => (π i).KFinite) d hd hb v.2.1.1.continuous v.2.2
    (fun k hk => hspan ▸ slice_mem_kFiniteLeviProduct v ⟨k, hk⟩)
  refine ⟨D * C * (N + 1 : ℝ) ^ E, by positivity, fun g => ?_⟩
  obtain ⟨q, k, rfl⟩ := exists_parabolic_mul_unitary (B := B) g
  let m := B.leviProjection F q
  let H := unitHeight (B.leviEmbedding F m)
  have hH : 0 < H := zero_lt_one.trans_le (one_le_unitHeight _)
  have hheight : H ≤ unitHeight (q.val * k.val) * (N + 1 : ℝ) := by
    refine (MajorantIntegrability.unitHeight_leviEmbedding_leviProjection_le B q).trans ?_
    calc
      unitHeight q.val = unitHeight (q.val * k.val * k.val⁻¹) := by rw [mul_inv_cancel_right]
      _ ≤ unitHeight (q.val * k.val) * unitHeight k.val⁻¹ := unitHeight_mul_le _ _
      _ ≤ _ := by
        rw [unitHeight_inv]
        exact mul_le_mul_of_nonneg_left (MajorantIntegrability.unitHeight_unitary_le k.2)
          (BlockUniformGrowth.unitHeight_nonneg _)
  change ‖v.1 (q.val * k.val)‖ ≤ _
  rw [apply_parabolic_mul_unitary v q k, norm_mul]
  calc
    ‖inducingCharacter B s m‖ * ‖slice B s f k m‖ ≤ (D * H ^ e) * (C * H ^ (∑ i, d i)) :=
      mul_le_mul (hχ m) (hCbound k k.2 m) (norm_nonneg _)
        (mul_nonneg hD (Real.rpow_nonneg hH.le _))
    _ = D * C * H ^ E := by
      rw [show E = e + ∑ i, d i from rfl, Real.rpow_add hH]
      ring
    _ ≤ D * C * (unitHeight (q.val * k.val) * (N + 1 : ℝ)) ^ E :=
      mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hH.le hheight hE) (mul_nonneg hD hC)
    _ = _ := by
      rw [Real.mul_rpow (BlockUniformGrowth.unitHeight_nonneg _) (by positivity)]
      ring

end Langlands.NormalizedIntertwining.Archimedean
