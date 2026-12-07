import Langlands.Representation.NormalizedIntertwining.Archimedean.PositiveIntertwiningConvergence
import Langlands.Representation.NormalizedIntertwining.Archimedean.IntertwiningHeightBound
import Langlands.Representation.NormalizedIntertwining.Archimedean.UnnormalizedExistenceInputs
import Langlands.Representation.NormalizedIntertwining.Archimedean.TransferCombinatorics
import Langlands.Group.GL.TriangularParabolic
import Langlands.Group.GL.PermutationConjugateUnipotent
import Langlands.Representation.Geometric.WeylMinimalRepresentativeProof

/-!
# Integrability of majorants of archimedean intertwining integrals

This module proves `IntertwiningMajorantIntegrability`: over `ℝ` and `ℂ`, a continuous function
dominated on `G = M N K` by `∏_i |det m_i|^{λ_i + ρ_i} ‖m‖_H^{c₀}` has integrable intertwining
integrand `x ↦ Φ(w_σ⁻¹ n(x) g)` once the gaps `λ_i - λ_j` on the inversions of `σ` exceed a
constant depending on `N` and `c₀`. See the paired Markdown.
-/

noncomputable section

open scoped Matrix Matrix.Norms.Operator NNReal ENNReal
open MeasureTheory Module

namespace Langlands.NormalizedIntertwining.Archimedean

open Langlands.GeneralLinear Langlands.Archimedean Langlands.HarmonicAnalysis SphericalWeight

set_option backward.isDefEq.respectTransparency false

namespace MajorantIntegrability

variable {F : Type} [RCLike F] {N : ℕ}

/-! ### Spherical weights -/

/-- `φ_{t e} = φ_e ^ t`. -/
theorem sphericalWeight_smul (t : ℝ) (e : Fin N → ℝ) (g : Langlands.GeneralLinear N F) :
    sphericalWeight (t • e) g = sphericalWeight e g ^ t := by
  obtain ⟨a, u, k, hk, rfl⟩ :=
    PrincipalSeries.exists_diagonalUnits_mul_upperUnipotent_mul_unitaryCompact g
  rw [sphericalWeight_iwasawa _ a u hk, sphericalWeight_iwasawa _ a u hk,
    ← Real.finsetProd_rpow _ _ fun p _ => Real.rpow_nonneg (norm_nonneg _) _]
  refine Finset.prod_congr rfl fun p _ => ?_
  rw [Pi.smul_apply, smul_eq_mul, ← Real.rpow_mul (norm_nonneg _), mul_comm]

/-- Left multiplication by a diagonal matrix with entries of norm one leaves `φ_e` unchanged. -/
theorem sphericalWeight_diagonal_mul (e : Fin N → ℝ) {D : Langlands.GeneralLinear N F}
    {d : Fin N → F} (hD : D.val = Matrix.diagonal d) (hd : ∀ p, ‖d p‖ = 1)
    (g : Langlands.GeneralLinear N F) :
    sphericalWeight e (D * g) = sphericalWeight e g := by
  have hT : D.val.IsUpperTriangular := by
    rw [hD]
    exact Matrix.blockTriangular_diagonal _
  rw [sphericalWeight_upperTriangular_mul e hT g, hD]
  simp [hd]

/-! ### Block exponents -/

variable (F) in
/-- The spherical exponent `e_p = [F : ℝ] (λ_{b(p)} + ρ_{b(p)})` of a block exponent `λ`, where
`b(p)` is the block of the coordinate `p`. -/
def blockExponent (B : BlockShape N) (lam : Fin B.length → ℝ) : Fin N → ℝ :=
  fun p => (finrank ℝ F : ℝ) *
    (lam (B.coordinateBlock p) + blockHalfExponent B.size (B.coordinateBlock p))

/-- The half exponents `ρ_i` decrease along the blocks. -/
theorem blockHalfExponent_antitone {c : ℕ} (size : Fin c → ℕ) {i j : Fin c} (hij : i < j) :
    blockHalfExponent size j ≤ blockHalfExponent size i := by
  unfold blockHalfExponent
  have h1 : (∑ k ∈ Finset.univ.filter (fun k => j < k), size k) ≤
      ∑ k ∈ Finset.univ.filter (fun k => i < k), size k :=
    Finset.sum_le_sum_of_subset fun k hk => by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢
      exact hij.trans hk
  have h2 : (∑ k ∈ Finset.univ.filter (fun k => k < i), size k) ≤
      ∑ k ∈ Finset.univ.filter (fun k => k < j), size k :=
    Finset.sum_le_sum_of_subset fun k hk => by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢
      exact hk.trans hij
  have h1' : ((∑ k ∈ Finset.univ.filter (fun k => j < k), size k : ℕ) : ℝ) ≤
      ((∑ k ∈ Finset.univ.filter (fun k => i < k), size k : ℕ) : ℝ) := by exact_mod_cast h1
  have h2' : ((∑ k ∈ Finset.univ.filter (fun k => k < i), size k : ℕ) : ℝ) ≤
      ((∑ k ∈ Finset.univ.filter (fun k => k < j), size k : ℕ) : ℝ) := by exact_mod_cast h2
  linarith

/-! ### The Levi factor of an upper triangular matrix -/

/-- The block diagonal part of an element of the parabolic has smaller `ℓ∞` operator norm. -/
theorem norm_leviEmbedding_leviProjection_le (B : BlockShape N) (q : B.parabolic F) :
    ‖(B.leviEmbedding F (B.leviProjection F q)).val‖ ≤ ‖q.val.val‖ := by
  refine HeightBound.norm_le_norm_of_apply_le fun r c => ?_
  obtain ⟨⟨i, a⟩, rfl⟩ := B.indexEquiv.surjective r
  obtain ⟨⟨j, b⟩, rfl⟩ := B.indexEquiv.surjective c
  change ‖B.leviEmbedding F (B.leviProjection F q) (B.index i a) (B.index j b)‖ ≤
    ‖q.val.val (B.index i a) (B.index j b)‖
  by_cases hij : i = j
  · subst hij
    rw [B.leviEmbedding_apply_same, B.leviProjection_apply]
  · rw [B.leviEmbedding_apply_ne F _ a b hij, norm_zero]
    exact norm_nonneg _

/-- The height of the block diagonal part of an element of the parabolic is at most its
height. -/
theorem unitHeight_leviEmbedding_leviProjection_le (B : BlockShape N) (q : B.parabolic F) :
    unitHeight (A := Matrix (Fin N) (Fin N) F) (B.leviEmbedding F (B.leviProjection F q)) ≤
      unitHeight (A := Matrix (Fin N) (Fin N) F) q.val := by
  unfold unitHeight
  refine max_le_max le_rfl (max_le_max (norm_leviEmbedding_leviProjection_le B q) ?_)
  rw [← map_inv, ← map_inv]
  exact norm_leviEmbedding_leviProjection_le B q⁻¹

/-- A unitary matrix has height at most `N + 1`. -/
theorem unitHeight_unitary_le {k : Langlands.GeneralLinear N F} (hk : k ∈ unitaryCompact F N) :
    unitHeight (A := Matrix (Fin N) (Fin N) F) k ≤ N + 1 := by
  have h1 := HeightBound.norm_unitary_le hk
  have h2 := HeightBound.norm_unitary_le ((unitaryCompact F N).inv_mem hk)
  refine max_le (by linarith [(Nat.cast_nonneg N : (0 : ℝ) ≤ N)]) (max_le ?_ ?_) <;> linarith

/-- **Levi reduction.** A function dominated by the block majorant is dominated by the spherical
weight of the block exponent times a power of the height. -/
theorem abs_le_of_majorant (B : BlockShape N) (lam : Fin B.length → ℝ) (c₀ : ℝ)
    {Φ : Langlands.GeneralLinear N F → ℝ}
    (hΦ : ∀ (m : B.Levi F) (u : Langlands.GeneralLinear N F), u ∈ B.unipotentSubgroup F →
      ∀ k ∈ unitaryCompact F N,
        |Φ (B.leviEmbedding F m * u * k)| ≤
          (∏ i, ((normalizedDeterminantAbs F (B.size i) (m i) : ℝ≥0ˣ) : ℝ) ^
              (lam i + blockHalfExponent B.size i)) *
            unitHeight (A := Matrix (Fin N) (Fin N) F) (B.leviEmbedding F m) ^ c₀)
    (h : Langlands.GeneralLinear N F) :
    |Φ h| ≤ sphericalWeight (blockExponent F B lam) h *
      ((N + 1) * unitHeight (A := Matrix (Fin N) (Fin N) F) h) ^ max c₀ 0 := by
  obtain ⟨a, u, k, hk, rfl⟩ :=
    PrincipalSeries.exists_diagonalUnits_mul_upperUnipotent_mul_unitaryCompact h
  set T : Langlands.GeneralLinear N F := Iwasawa.diagonalUnits a * u.val with hTdef
  have hT : T.val.IsUpperTriangular := (Matrix.blockTriangular_diagonal _).mul u.2.1
  have hTdiag : ∀ l, T.val l l = a l := fun l => by
    rw [hTdef, Units.val_mul, Iwasawa.diagonalUnits_val, Matrix.diagonal_mul, u.2.2 l, mul_one]
  set p : B.parabolic F := ⟨T, B.mem_parabolic_of_isUpperTriangular T hT⟩ with hpdef
  set m : B.Levi F := B.leviProjection F p with hmdef
  set v : B.parabolic F := (B.leviInParabolic F m)⁻¹ * p with hvdef
  have hv : v.val ∈ B.unipotentSubgroup F := by
    refine Subgroup.mem_map.mpr ⟨v, ?_, rfl⟩
    change B.leviProjection F v = 1
    rw [hvdef, map_mul, map_inv, BlockShape.leviProjection_section, hmdef, inv_mul_cancel]
  have hTv : T = B.leviEmbedding F m * v.val := by
    rw [← B.leviInParabolic_val, ← Subgroup.coe_mul, hvdef, mul_inv_cancel_left]
  have hmain := hΦ m v.val hv k hk
  rw [← hTv] at hmain
  -- the determinant factor is the spherical weight
  have hdet : ∀ i, ((normalizedDeterminantAbs F (B.size i) (m i) : ℝ≥0ˣ) : ℝ) =
      ∏ q, ‖(a (B.index i q) : F)‖ ^ finrank ℝ F := by
    intro i
    rw [normalizedDeterminantAbs_apply]
    have hup : ((m i : Langlands.GeneralLinear (B.size i) F) :
        Matrix (Fin (B.size i)) (Fin (B.size i)) F).IsUpperTriangular := fun x y hyx => by
      change B.leviProjection F p i x y = 0
      rw [B.leviProjection_apply]
      exact hT ((Geometric.index_strictMono B i) hyx)
    rw [Matrix.det_of_isUpperTriangular hup, norm_prod, ← Finset.prod_pow]
    refine Finset.prod_congr rfl fun q _ => ?_
    change ‖B.leviProjection F p i q q‖ ^ _ = _
    rw [B.leviProjection_apply]
    exact congrArg (fun z : F => ‖z‖ ^ finrank ℝ F) (hTdiag _)
  have hφ : (∏ i, ((normalizedDeterminantAbs F (B.size i) (m i) : ℝ≥0ˣ) : ℝ) ^
      (lam i + blockHalfExponent B.size i)) = sphericalWeight (blockExponent F B lam) (T * k) := by
    rw [hTdef, sphericalWeight_iwasawa _ a u hk,
      ← Equiv.prod_comp B.indexEquiv (fun p => ‖(a p : F)‖ ^ blockExponent F B lam p),
      Fintype.prod_sigma]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [hdet, ← Real.finsetProd_rpow _ _ fun q _ => by positivity]
    refine Finset.prod_congr rfl fun q _ => ?_
    have hb : B.coordinateBlock (B.indexEquiv ⟨i, q⟩) = i := by
      change (B.indexEquiv.symm (B.indexEquiv ⟨i, q⟩)).1 = i
      rw [Equiv.symm_apply_apply]
    rw [← Real.rpow_natCast, ← Real.rpow_mul (norm_nonneg _), blockExponent, hb]
    rfl
  -- the height factor
  have hHT : unitHeight (A := Matrix (Fin N) (Fin N) F) T ≤
      (N + 1) * unitHeight (A := Matrix (Fin N) (Fin N) F) (T * k) := by
    calc unitHeight (A := Matrix (Fin N) (Fin N) F) T
        = unitHeight (A := Matrix (Fin N) (Fin N) F) (T * k * k⁻¹) := by rw [mul_inv_cancel_right]
      _ ≤ unitHeight (A := Matrix (Fin N) (Fin N) F) (T * k) *
            unitHeight (A := Matrix (Fin N) (Fin N) F) k⁻¹ := unitHeight_mul_le _ _
      _ ≤ unitHeight (A := Matrix (Fin N) (Fin N) F) (T * k) * (N + 1) := by
          rw [unitHeight_inv]
          exact mul_le_mul_of_nonneg_left (unitHeight_unitary_le hk)
            (zero_le_one.trans (one_le_unitHeight _))
      _ = _ := mul_comm _ _
  have hHm : unitHeight (A := Matrix (Fin N) (Fin N) F) (B.leviEmbedding F m) ≤
      unitHeight (A := Matrix (Fin N) (Fin N) F) T :=
    unitHeight_leviEmbedding_leviProjection_le B p
  have hpow : unitHeight (A := Matrix (Fin N) (Fin N) F) (B.leviEmbedding F m) ^ c₀ ≤
      ((N + 1) * unitHeight (A := Matrix (Fin N) (Fin N) F) (T * k)) ^ max c₀ 0 := by
    by_cases hc : 0 ≤ c₀
    · rw [max_eq_left hc]
      exact Real.rpow_le_rpow (zero_le_one.trans (one_le_unitHeight _)) (hHm.trans hHT) hc
    · push Not at hc
      rw [max_eq_right hc.le, Real.rpow_zero]
      exact Real.rpow_le_one_of_one_le_of_nonpos (one_le_unitHeight _) hc.le
  calc |Φ (T * k)| ≤ _ := hmain
    _ ≤ _ := by
      rw [hφ]
      exact mul_le_mul_of_nonneg_left hpow (sphericalWeight_pos _ _).le

/-- **Spherical majorant.** For a fixed `S`, on the translates `h` with `h S⁻¹` lower
unitriangular, a function dominated by the block majorant is dominated by a multiple of the
spherical weight of `e + max c₀ 0 • f`, `e` the block exponent and `f_p = N (p + 1)`. -/
theorem exists_abs_le_sphericalWeight (B : BlockShape N) (lam : Fin B.length → ℝ) (c₀ : ℝ)
    {Φ : Langlands.GeneralLinear N F → ℝ}
    (hΦ : ∀ (m : B.Levi F) (u : Langlands.GeneralLinear N F), u ∈ B.unipotentSubgroup F →
      ∀ k ∈ unitaryCompact F N,
        |Φ (B.leviEmbedding F m * u * k)| ≤
          (∏ i, ((normalizedDeterminantAbs F (B.size i) (m i) : ℝ≥0ˣ) : ℝ) ^
              (lam i + blockHalfExponent B.size i)) *
            unitHeight (A := Matrix (Fin N) (Fin N) F) (B.leviEmbedding F m) ^ c₀)
    (S : Langlands.GeneralLinear N F) :
    ∃ K : ℝ, ∀ h : Langlands.GeneralLinear N F, (h * S⁻¹).val.IsLowerTriangular →
      (∀ i, (h * S⁻¹).val i i = 1) →
      |Φ h| ≤ K * sphericalWeight
        (blockExponent F B lam + max c₀ 0 • HeightBound.heightExponent N) h := by
  obtain ⟨C, hC⟩ := HeightBound.exists_unitHeight_le (F := F) S
  refine ⟨((N + 1) * |C|) ^ max c₀ 0, fun h hl h1 => ?_⟩
  have hH0 : 0 ≤ (N + 1) * unitHeight (A := Matrix (Fin N) (Fin N) F) h :=
    mul_nonneg (by positivity) (zero_le_one.trans (one_le_unitHeight _))
  have hH : (N + 1) * unitHeight (A := Matrix (Fin N) (Fin N) F) h ≤
      (N + 1) * |C| * sphericalWeight (HeightBound.heightExponent N) h := by
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left ((hC h hl h1).trans
      (mul_le_mul_of_nonneg_right (le_abs_self C) (sphericalWeight_pos _ _).le)) (by positivity)
  calc |Φ h| ≤ sphericalWeight (blockExponent F B lam) h *
        ((N + 1) * unitHeight (A := Matrix (Fin N) (Fin N) F) h) ^ max c₀ 0 :=
        abs_le_of_majorant B lam c₀ hΦ h
    _ ≤ sphericalWeight (blockExponent F B lam) h *
        ((N + 1) * |C| * sphericalWeight (HeightBound.heightExponent N) h) ^ max c₀ 0 :=
        mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hH0 hH (le_max_right _ _))
          (sphericalWeight_pos _ _).le
    _ = _ := by
        rw [Real.mul_rpow (by positivity) (sphericalWeight_pos _ _).le, ← sphericalWeight_smul,
          sphericalWeight_add]
        ring

/-! ### The integrand in inversion coordinates -/

/-- The entries of `D⁻¹ (P⁻¹ n P) D`, `P` the permutation matrix of `τ` and `D = titsSign F τ`. -/
theorem titsSign_conj_apply (τ : Equiv.Perm (Fin N)) (n : Langlands.GeneralLinear N F)
    (i j : Fin N) :
    ((titsSign F τ)⁻¹ * (permutation N F τ)⁻¹ * n * permutation N F τ * titsSign F τ :
        Langlands.GeneralLinear N F) i j =
      (-1 : F) ^ titsExponent τ i * n (τ i) (τ j) * (-1 : F) ^ titsExponent τ j := by
  have h : ((titsSign F τ)⁻¹ * (permutation N F τ)⁻¹ * n * permutation N F τ * titsSign F τ :
      Langlands.GeneralLinear N F) =
      (titsSign F τ)⁻¹ * ((permutation N F τ)⁻¹ * n * permutation N F τ) * titsSign F τ := by
    simp only [mul_assoc]
  rw [h]
  change (Matrix.diagonal (fun j => (-1 : F) ^ titsExponent τ j) *
      ((permutation N F τ)⁻¹ * n * permutation N F τ : Langlands.GeneralLinear N F).val *
      Matrix.diagonal (fun j => (-1 : F) ^ titsExponent τ j)) i j = _
  rw [Matrix.mul_diagonal, Matrix.diagonal_mul]
  exact congrArg (fun z => (-1 : F) ^ titsExponent τ i * z * (-1 : F) ^ titsExponent τ j)
    (permutation_inv_conj_entry τ n i j)

/-- For `n ∈ U ∩ τ U⁻ τ⁻¹`, the conjugate `D⁻¹ P⁻¹ n P D = t(τ)⁻¹ n t(τ)` (`P` and `D`
as in `titsSign_conj_apply`, `t(τ) = P D` the Tits lift) is lower unitriangular. -/
theorem titsSign_conj_lower {τ : Equiv.Perm (Fin N)} {n : Langlands.GeneralLinear N F}
    (hn : n ∈ inversionUnipotent F τ) :
    ((titsSign F τ)⁻¹ * (permutation N F τ)⁻¹ * n * permutation N F τ * titsSign F τ :
        Langlands.GeneralLinear N F).val.IsLowerTriangular ∧
      ∀ i, ((titsSign F τ)⁻¹ * (permutation N F τ)⁻¹ * n * permutation N F τ * titsSign F τ :
        Langlands.GeneralLinear N F).val i i = 1 := by
  rw [mem_inversionUnipotent_iff] at hn
  refine ⟨fun i j hij => ?_, fun i => ?_⟩
  · change i < j at hij
    rw [titsSign_conj_apply, hn.2 (τ i) (τ j) (by simpa using hij), mul_zero, zero_mul]
  · rw [titsSign_conj_apply, ((mem_upperUnipotent_iff _ F _).mp hn.1).2 (τ i), mul_one,
      ← mul_pow, neg_one_mul, neg_neg, one_pow]

/-! ### The root condition -/

/-- If every block inversion `(i, j)` of `σ` has `lam i - lam j > (m + 1) + c₁ (m + 1)²`, with
`c₁ = max c₀ 0`, then the exponent `e = blockExponent F B lam + c₁ • heightExponent (m + 1)`
satisfies the root condition of the coordinate permutation `τ = B.blockPermutation σ⁻¹`. -/
theorem rootCondition_blockExponent {m : ℕ} (B : BlockShape (m + 1))
    (σ : Equiv.Perm (Fin B.length)) (c₀ : ℝ) (lam : Fin B.length → ℝ)
    (hlam : ∀ ij ∈ permutationInversions B.length σ,
      (m + 1 : ℝ) + max c₀ 0 * (m + 1 : ℝ) ^ 2 < lam ij.1 - lam ij.2) :
    PositiveIntertwining.RootCondition F (B.blockPermutation σ⁻¹)
      (blockExponent F B lam + max c₀ 0 • HeightBound.heightExponent (m + 1)) := by
  intro i j hij hτij
  have hmem : (i, j) ∈ permutationInversions (BlockShape.singletons (m + 1)).length
      (singletonPermutation B σ) :=
    (mem_permutationInversions_iff _ _ _).mpr ⟨hij, hτij⟩
  have hblock := mem_permutationInversions_of_singletonPermutation B σ hmem
  have hlt := ((mem_permutationInversions_iff _ _ _).mp hblock).1
  have hc := hlam _ hblock
  have hρ := blockHalfExponent_antitone B.size hlt
  have hd : (1 : ℝ) ≤ finrank ℝ F := by exact_mod_cast Module.finrank_pos (R := ℝ) (M := F)
  have hij' : ((i : ℕ) : ℝ) + 1 ≤ (j : ℕ) := by exact_mod_cast (Fin.lt_def.mp hij)
  have hj : ((j : ℕ) : ℝ) ≤ m := by exact_mod_cast Nat.lt_succ_iff.mp j.isLt
  have hi0 : (0 : ℝ) ≤ (i : ℕ) := Nat.cast_nonneg _
  have hc₁0 : 0 ≤ max c₀ 0 := le_max_right _ _
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, blockExponent,
    HeightBound.heightExponent]
  set c₁ : ℝ := max c₀ 0
  set d : ℝ := (finrank ℝ F : ℝ)
  set δ : ℝ := ((j : ℕ) : ℝ) - (i : ℕ)
  have hδ0 : 0 < δ := by simp only [δ]; linarith
  have hδ : δ ≤ m + 1 := by simp only [δ]; linarith
  have hΛ : d * ((m + 1 : ℝ) + c₁ * (m + 1 : ℝ) ^ 2) <
      d * (lam (B.coordinateBlock i) - lam (B.coordinateBlock j)) :=
    mul_lt_mul_of_pos_left hc (by linarith)
  have h1 : d * δ ≤ d * (m + 1) := mul_le_mul_of_nonneg_left hδ (by linarith)
  have h2 : c₁ * (m + 1) * δ ≤ d * (c₁ * (m + 1 : ℝ) ^ 2) := by
    have h3 : c₁ * (m + 1) * δ ≤ c₁ * (m + 1) * (m + 1) :=
      mul_le_mul_of_nonneg_left hδ (by positivity)
    have h4 : c₁ * (m + 1 : ℝ) ^ 2 ≤ d * (c₁ * (m + 1 : ℝ) ^ 2) :=
      le_mul_of_one_le_left (by positivity) hd
    nlinarith
  have h5 : 0 ≤ d * (blockHalfExponent B.size (B.coordinateBlock i) -
      blockHalfExponent B.size (B.coordinateBlock j)) :=
    mul_nonneg (by linarith) (by linarith)
  have hgoal : d * δ < d * (lam (B.coordinateBlock i) +
      blockHalfExponent B.size (B.coordinateBlock i)) + c₁ * ((m + 1 : ℕ) * ((i : ℕ) + 1)) -
      (d * (lam (B.coordinateBlock j) + blockHalfExponent B.size (B.coordinateBlock j)) +
        c₁ * ((m + 1 : ℕ) * ((j : ℕ) + 1))) := by
    push_cast
    nlinarith
  exact hgoal

/-! ### Integrability in inversion coordinates -/

/-- **Integrability in inversion coordinates.** If the exponent
`e = blockExponent F B lam + max c₀ 0 • heightExponent (m + 1)` satisfies the root condition of
`τ`, then every continuous function dominated by the block majorant is integrable along
`X ↦ t(τ)⁻¹ n_τ(X) g`, `n_τ(X)` the element of `U ∩ τ U⁻ τ⁻¹` with inversion coordinates `X`. -/
theorem integrable_titsLift_inversionCoordinates [MeasurableSpace F] [BorelSpace F]
    (μ : Measure F) [μ.IsAddHaarMeasure] {m : ℕ} (B : BlockShape (m + 1))
    (lam : Fin B.length → ℝ) (c₀ : ℝ) (τ : Equiv.Perm (Fin (m + 1)))
    (he : PositiveIntertwining.RootCondition F τ
      (blockExponent F B lam + max c₀ 0 • HeightBound.heightExponent (m + 1)))
    {Φ : Langlands.GeneralLinear (m + 1) F → ℝ} (hΦc : Continuous Φ)
    (hΦ : ∀ (m' : B.Levi F) (u : Langlands.GeneralLinear (m + 1) F), u ∈ B.unipotentSubgroup F →
      ∀ k ∈ unitaryCompact F (m + 1),
        |Φ (B.leviEmbedding F m' * u * k)| ≤
          (∏ i, ((normalizedDeterminantAbs F (B.size i) (m' i) : ℝ≥0ˣ) : ℝ) ^
              (lam i + blockHalfExponent B.size i)) *
            unitHeight (A := Matrix (Fin (m + 1)) (Fin (m + 1)) F) (B.leviEmbedding F m') ^ c₀)
    (g : Langlands.GeneralLinear (m + 1) F) :
    Integrable (fun X : InversionRoot τ → F =>
        Φ ((titsLift F τ)⁻¹ * ((inversionCoordinates (F := F) τ).symm X).val * g))
      (Measure.pi fun _ => μ) := by
  set e : Fin (m + 1) → ℝ :=
    blockExponent F B lam + max c₀ 0 • HeightBound.heightExponent (m + 1) with he_def
  set P : Langlands.GeneralLinear (m + 1) F := permutation (m + 1) F τ with hP
  set D : Langlands.GeneralLinear (m + 1) F := titsSign F τ with hD
  have hw : titsLift F τ = P * D := rfl
  set S : Langlands.GeneralLinear (m + 1) F := D⁻¹ * P⁻¹ * g with hS
  obtain ⟨K, hK⟩ := exists_abs_le_sphericalWeight B lam c₀ hΦ S
  have hbound : ∀ X : InversionRoot τ → F,
      ‖Φ ((titsLift F τ)⁻¹ * ((inversionCoordinates (F := F) τ).symm X).val * g)‖ₑ ≤
        ENNReal.ofReal |K| * ENNReal.ofReal
          (sphericalWeight e (P⁻¹ * ((inversionCoordinates (F := F) τ).symm X).val * g)) := by
    intro X
    set n := (inversionCoordinates (F := F) τ).symm X with hn
    have hconj : (titsLift F τ)⁻¹ * n.val * g * S⁻¹ = D⁻¹ * P⁻¹ * n.val * P * D := by
      rw [hw, hS]
      group
    have hlow := titsSign_conj_lower (F := F) n.2
    rw [← hconj] at hlow
    have h1 := hK _ hlow.1 hlow.2
    rw [Real.enorm_eq_ofReal_abs, ← ENNReal.ofReal_mul (abs_nonneg K)]
    refine ENNReal.ofReal_le_ofReal (h1.trans ?_)
    have hsw : sphericalWeight e ((titsLift F τ)⁻¹ * n.val * g) =
        sphericalWeight e (P⁻¹ * n.val * g) := by
      rw [hw, mul_inv_rev, mul_assoc D⁻¹, mul_assoc D⁻¹]
      exact sphericalWeight_diagonal_mul e (d := fun j => (-1 : F) ^ titsExponent τ j) rfl
        (fun p => by simp) _
    rw [hsw]
    exact mul_le_mul_of_nonneg_right (le_abs_self K) (sphericalWeight_pos _ _).le
  have hmeas : Continuous fun X : InversionRoot τ → F =>
      Φ ((titsLift F τ)⁻¹ * ((inversionCoordinates (F := F) τ).symm X).val * g) :=
    hΦc.comp ((continuous_const.mul (continuous_subtype_val.comp
      (inversionCoordinates (F := F) τ).symm.continuous)).mul continuous_const)
  refine ⟨hmeas.aestronglyMeasurable, ?_⟩
  unfold HasFiniteIntegral
  calc ∫⁻ X, ‖Φ ((titsLift F τ)⁻¹ * ((inversionCoordinates (F := F) τ).symm X).val * g)‖ₑ
        ∂(Measure.pi fun _ => μ)
      ≤ ∫⁻ X, ENNReal.ofReal |K| * ENNReal.ofReal
          (sphericalWeight e (P⁻¹ * ((inversionCoordinates (F := F) τ).symm X).val * g))
        ∂(Measure.pi fun _ => μ) := lintegral_mono hbound
    _ = ENNReal.ofReal |K| * PositiveIntertwining.positiveIntegral μ τ
          (fun h => ENNReal.ofReal (sphericalWeight e h)) g :=
        lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    _ < ⊤ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top
        (PositiveIntertwining.positiveIntegral_spherical_lt_top μ τ he g)

/-! ### The theorem -/

/-- **Integrability of majorants of intertwining integrals** over an archimedean field. -/
theorem intertwiningMajorantIntegrabilityFor [MeasurableSpace F] [BorelSpace F] :
    IntertwiningMajorantIntegrabilityFor F := by
  intro μ N B σ c₀
  cases N with
  | zero =>
    refine ⟨0, fun lam _ Φ _ _ g => ?_⟩
    rw [integrable_inversionRadical_iff B σ F μ.measure
      (fun n => Φ ((weylRepresentative F B σ)⁻¹ * n * g))]
    have : IsEmpty (InversionRoot (B.blockPermutation σ⁻¹)) := ⟨fun ij => ij.1.1.elim0⟩
    rw [Measure.pi_of_empty]
    exact integrable_dirac enorm_lt_top
  | succ m =>
    refine ⟨(m + 1 : ℝ) + max c₀ 0 * (m + 1 : ℝ) ^ 2, fun lam hlam Φ hΦc hΦ g => ?_⟩
    rw [integrable_inversionRadical_iff B σ F μ.measure
      (fun n => Φ ((weylRepresentative F B σ)⁻¹ * n * g))]
    exact integrable_titsLift_inversionCoordinates μ.measure B lam c₀ (B.blockPermutation σ⁻¹)
      (rootCondition_blockExponent B σ c₀ lam hlam) hΦc hΦ g

end MajorantIntegrability

/-- **Integrability of majorants of archimedean intertwining integrals** over `ℝ` and `ℂ`. -/
theorem intertwiningMajorantIntegrability : IntertwiningMajorantIntegrability :=
  ⟨MajorantIntegrability.intertwiningMajorantIntegrabilityFor,
    MajorantIntegrability.intertwiningMajorantIntegrabilityFor⟩

end Langlands.NormalizedIntertwining.Archimedean
