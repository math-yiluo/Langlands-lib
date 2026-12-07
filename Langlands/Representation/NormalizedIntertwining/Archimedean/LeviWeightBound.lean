import Langlands.Representation.NormalizedIntertwining.Archimedean.RightDerivativeCalculus
import Langlands.Representation.NormalizedIntertwining.Archimedean.BorelFlatWeight
import Langlands.Representation.NormalizedIntertwining.Archimedean.PrincipalSeriesCompactPicture
import Langlands.Representation.NormalizedIntertwining.Archimedean.AdjacentLanding
import Langlands.Representation.Archimedean.PrincipalSeriesAdmissible
import Langlands.Representation.Jacquet.CoprimeBlockConjugation
import Langlands.Representation.Geometric.WeylMinimalRepresentativeProof

/-!
# Borel weights of principal series vectors on block Levi elements

For `F = ℝ` or `ℂ`, a `K`-finite vector `f` of a principal series of `GL_N(F)` induced from
characters of the diagonal torus is bounded by a multiple of an explicit weight built from the
Iwasawa coordinates (the Library's Gram-determinant logarithms `logWeight`). On elements
`y · m · κ` with `y` in the compact block Levi, `m` in a block Levi and `κ ∈ K`, this weight is
bounded by `∏_i |det m_i|^{β_i}` times a power of the height of `m`. See the paired Markdown.
-/

noncomputable section

open scoped Manifold ContDiff Matrix.Norms.Operator NNReal

set_option backward.isDefEq.respectTransparency false

namespace Langlands.NormalizedIntertwining.Archimedean

open Langlands.GeneralLinear Langlands.Archimedean Langlands.HarmonicAnalysis BlockShape

variable {F : Type} [RCLike F]

/-! ### Entries, unitary matrices and Iwasawa diagonals -/

/-- An entry is bounded by the `ℓ^∞` operator norm. -/
theorem norm_entry_le_opNorm {n : ℕ} (A : Matrix (Fin n) (Fin n) F) (i j : Fin n) :
    ‖A i j‖ ≤ ‖A‖ := by
  rw [Matrix.linfty_opNorm_def]
  have h1 : ‖A i j‖₊ ≤ ∑ k, ‖A i k‖₊ :=
    Finset.single_le_sum (f := fun k => ‖A i k‖₊) (fun k _ => zero_le) (Finset.mem_univ j)
  have h2 : ∑ k, ‖A i k‖₊ ≤ Finset.univ.sup fun i => ∑ k, ‖A i k‖₊ :=
    Finset.le_sup (f := fun i => ∑ k, ‖A i k‖₊) (Finset.mem_univ i)
  have h3 := NNReal.coe_le_coe.mpr (h1.trans h2)
  simpa only [coe_nnnorm] using h3

/-- The unitary matrices are uniformly bounded, with a bound at least one. -/
theorem exists_norm_unitaryCompact_le (n : ℕ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ k ∈ unitaryCompact F n, ‖(k : Matrix (Fin n) (Fin n) F)‖ ≤ C := by
  obtain ⟨C, hC⟩ := ((isCompact_unitaryCompact_set F n).image
    (continuous_norm.comp Units.continuous_val)).bddAbove
  exact ⟨max 1 C, le_max_left _ _, fun k hk => (hC ⟨k, hk, rfl⟩).trans (le_max_right _ _)⟩

/-- The diagonal of an Iwasawa decomposition `g = a u k` is bounded by `‖g‖ ‖k⁻¹‖`. -/
theorem norm_iwasawaDiagonal_le {n : ℕ} (a : Fin n → Fˣ) {u k : Langlands.GeneralLinear n F}
    (hu : u ∈ upperUnipotent n F) (q : Fin n) :
    ‖(a q : F)‖ ≤ ‖((Iwasawa.diagonalUnits a * u * k : Langlands.GeneralLinear n F) :
        Matrix (Fin n) (Fin n) F)‖ * ‖((k⁻¹ : Langlands.GeneralLinear n F) :
          Matrix (Fin n) (Fin n) F)‖ := by
  have he : ((Iwasawa.diagonalUnits a * u * k * k⁻¹ : Langlands.GeneralLinear n F) :
      Matrix (Fin n) (Fin n) F) q q = a q := by
    rw [mul_inv_cancel_right, Units.val_mul, Iwasawa.diagonalUnits_val, Matrix.diagonal_mul,
      ((mem_upperUnipotent_iff n F u).mp hu).2 q, mul_one]
  rw [← he, Units.val_mul]
  exact (norm_entry_le_opNorm _ q q).trans (norm_mul_le _ _)

/-- The inverse diagonal of an Iwasawa decomposition `g = a u k` is bounded by `‖k‖ ‖g⁻¹‖`. -/
theorem norm_inv_iwasawaDiagonal_le {n : ℕ} (a : Fin n → Fˣ) {u k : Langlands.GeneralLinear n F}
    (hu : u ∈ upperUnipotent n F) (q : Fin n) :
    ‖((a q)⁻¹ : F)‖ ≤ ‖(k : Matrix (Fin n) (Fin n) F)‖ *
      ‖(((Iwasawa.diagonalUnits a * u * k)⁻¹ : Langlands.GeneralLinear n F) :
        Matrix (Fin n) (Fin n) F)‖ := by
  have hu' : u⁻¹ ∈ upperUnipotent n F := inv_mem hu
  have he : ((k * (Iwasawa.diagonalUnits a * u * k)⁻¹ : Langlands.GeneralLinear n F) :
      Matrix (Fin n) (Fin n) F) q q = ((a q)⁻¹ : F) := by
    have h1 : k * (Iwasawa.diagonalUnits a * u * k)⁻¹ = u⁻¹ * Iwasawa.diagonalUnits a⁻¹ := by
      rw [map_inv]
      group
    rw [h1, Units.val_mul, Iwasawa.diagonalUnits_val, Matrix.mul_diagonal,
      ((mem_upperUnipotent_iff n F _).mp hu').2 q, one_mul]
    simp
  rw [← he, Units.val_mul]
  exact (norm_entry_le_opNorm _ q q).trans (norm_mul_le _ _)

/-- `|log x| ≤ log M` when `x ≤ M` and `x⁻¹ ≤ M`. -/
theorem abs_log_le_log_of_le {x M : ℝ} (hx : 0 < x) (h1 : x ≤ M) (h2 : x⁻¹ ≤ M) :
    |Real.log x| ≤ Real.log M := by
  rw [abs_le]
  constructor
  · rw [neg_le, ← Real.log_inv]
    exact Real.log_le_log (inv_pos.mpr hx) h2
  · exact Real.log_le_log hx h1

/-! ### Block Iwasawa decompositions -/

variable {N : ℕ}

/-- The block diagonal embedding of upper unitriangular blocks is upper unitriangular. -/
theorem leviEmbedding_mem_upperUnipotent (B : BlockShape N) (u : B.Levi F)
    (hu : ∀ i, u i ∈ upperUnipotent (B.size i) F) :
    B.leviEmbedding F u ∈ upperUnipotent N F := by
  rw [mem_upperUnipotent_iff]
  refine ⟨fun x y hyx => ?_, fun x => ?_⟩
  · obtain ⟨⟨i, a⟩, rfl⟩ := B.indexEquiv.surjective x
    obtain ⟨⟨j, b⟩, rfl⟩ := B.indexEquiv.surjective y
    change B.leviEmbedding F u (B.index i a) (B.index j b) = 0
    change B.index j b < B.index i a at hyx
    by_cases hij : i = j
    · subst hij
      rw [B.leviEmbedding_apply_same]
      exact ((mem_upperUnipotent_iff _ F _).mp (hu i)).1 a b
        ((Geometric.index_strictMono B i).lt_iff_lt.mp hyx)
    · exact B.leviEmbedding_apply_ne F u a b hij
  · obtain ⟨⟨i, a⟩, rfl⟩ := B.indexEquiv.surjective x
    change B.leviEmbedding F u (B.index i a) (B.index i a) = 1
    rw [B.leviEmbedding_apply_same]
    exact ((mem_upperUnipotent_iff _ F _).mp (hu i)).2 a

/-- The concatenation of block diagonals, indexed by the standard coordinates. -/
def blockDiagonalUnits (B : BlockShape N) (d : ∀ i, Fin (B.size i) → Fˣ) : Fin N → Fˣ :=
  fun x => d (B.indexEquiv.symm x).1 (B.indexEquiv.symm x).2

theorem blockDiagonalUnits_index (B : BlockShape N) (d : ∀ i, Fin (B.size i) → Fˣ)
    (i : Fin B.length) (q : Fin (B.size i)) :
    blockDiagonalUnits B d (B.index i q) = d i q := by
  change d (B.indexEquiv.symm (B.indexEquiv ⟨i, q⟩)).1
    (B.indexEquiv.symm (B.indexEquiv ⟨i, q⟩)).2 = _
  rw [Equiv.symm_apply_apply]

/-- A block Levi element has an Iwasawa decomposition built blockwise: its block diagonal
matrix is `a u k` with `a` diagonal, `u` upper unitriangular and `k ∈ K`, and the product of the
diagonal entries of each block has the absolute value of the determinant of the block. -/
theorem exists_blockIwasawa (B : BlockShape N) (m : B.Levi F) :
    ∃ (d : ∀ i, Fin (B.size i) → Fˣ) (u k : Langlands.GeneralLinear N F),
      u ∈ upperUnipotent N F ∧ k ∈ unitaryCompact F N ∧
      B.leviEmbedding F m = Iwasawa.diagonalUnits (blockDiagonalUnits B d) * u * k ∧
      ∀ i, ‖Matrix.det ((m i : Langlands.GeneralLinear (B.size i) F) :
        Matrix (Fin (B.size i)) (Fin (B.size i)) F)‖ = ∏ q, ‖(d i q : F)‖ := by
  choose d u k hk hm using fun i =>
    PrincipalSeries.exists_diagonalUnits_mul_upperUnipotent_mul_unitaryCompact (m i)
  refine ⟨d, B.leviEmbedding F fun i => (u i : Langlands.GeneralLinear (B.size i) F),
    B.leviEmbedding F k,
    leviEmbedding_mem_upperUnipotent B _ fun i => (u i).2,
    PrincipalSeries.leviEmbedding_mem_unitaryCompact k hk, ?_, fun i => ?_⟩
  · have hm' : m = (fun i => Iwasawa.diagonalUnits (d i)) *
        (fun i => (u i : Langlands.GeneralLinear (B.size i) F)) * k := by
      funext i
      exact hm i
    rw [hm', map_mul, map_mul, Jacquet.leviEmbedding_diagonalUnits]
    rfl
  · have hkdet : ‖Matrix.det ((k i : Langlands.GeneralLinear (B.size i) F) :
        Matrix (Fin (B.size i)) (Fin (B.size i)) F)‖ = 1 :=
      CStarRing.norm_of_mem_unitary (Matrix.det_of_mem_unitary (hk i))
    rw [hm i, Units.val_mul, Units.val_mul, Matrix.det_mul, Matrix.det_mul, norm_mul, norm_mul,
      hkdet, mul_one, Iwasawa.diagonalUnits_val, Matrix.det_diagonal, norm_prod]
    have hdet : Matrix.det ((u i : Langlands.GeneralLinear (B.size i) F) :
        Matrix (Fin (B.size i)) (Fin (B.size i)) F) = 1 := by
      have hu := (mem_upperUnipotent_iff _ F _).mp (u i).2
      rw [Matrix.det_of_isUpperTriangular (fun a b hba => hu.1 a b hba)]
      exact Finset.prod_eq_one fun a _ => hu.2 a
    rw [hdet, norm_one, mul_one]

/-! ### The Borel weight -/

/-- The value of the Gram-determinant logarithm `L_l` at an Iwasawa decomposition `a u k`. -/
theorem logWeight_diagonalUnits_mul (a : Fin N → Fˣ) {u k : Langlands.GeneralLinear N F}
    (hu : u ∈ upperUnipotent N F) (hk : k ∈ unitaryCompact F N) (l : Fin N) :
    BorelFlatWeight.logWeight l (Iwasawa.diagonalUnits a * u * k) =
      (Module.finrank ℝ F : ℝ) * Real.log ‖(a l : F)‖ := by
  have hconj := diagonalUnits_conj_mem_upperUnipotent a hu
  have hconj' : Iwasawa.diagonalUnits a * u * (Iwasawa.diagonalUnits a)⁻¹ ∈
      (singletons N).unipotentSubgroup F := by
    rw [singletons_unipotentSubgroup]
    exact hconj
  have he : Iwasawa.diagonalUnits a * u * k =
      (⟨_, hconj'⟩ : (singletons N).unipotentSubgroup F).val *
        (singletons N).leviEmbedding F (singletonLevi F a) *
          (⟨k, hk⟩ : unitaryCompact F N).val := by
    rw [leviEmbedding_singletonLevi]
    group
  rw [he, BorelFlatWeight.logWeight_iwasawa, normalizedDeterminantAbs_apply,
    BorelFlatWeight.det_eq_entry, Real.log_pow]
  rfl

/-- The weight `exp (∑_l (r_l L_l + A_l |L_l|))` built from the Gram-determinant logarithms. -/
def borelWeight (r A : Fin N → ℝ) (g : Langlands.GeneralLinear N F) : ℝ :=
  Real.exp (∑ l, (r l * BorelFlatWeight.logWeight l g + A l * |BorelFlatWeight.logWeight l g|))

theorem borelWeight_nonneg (r A : Fin N → ℝ) (g : Langlands.GeneralLinear N F) :
    0 ≤ borelWeight r A g :=
  (Real.exp_pos _).le

theorem one_le_finrank_real : (1 : ℝ) ≤ Module.finrank ℝ F := by
  have h : 0 < Module.finrank ℝ F := Module.finrank_pos
  exact_mod_cast h

/-- `x^α ≤ exp (|α| |d log x|)` for `x > 0` and `d = [F : ℝ]`. -/
theorem rpow_le_exp_abs_log {x : ℝ} (hx : 0 < x) (α : ℝ) :
    x ^ α ≤ Real.exp (|α| * |(Module.finrank ℝ F : ℝ) * Real.log x|) := by
  rw [Real.rpow_def_of_pos hx]
  apply Real.exp_le_exp.mpr
  have hd := one_le_finrank_real (F := F)
  rw [abs_mul (Module.finrank ℝ F : ℝ), abs_of_pos (a := (Module.finrank ℝ F : ℝ)) (by linarith)]
  calc Real.log x * α ≤ |Real.log x * α| := le_abs_self _
    _ = |α| * |Real.log x| := by rw [abs_mul, mul_comm]
    _ ≤ |α| * ((Module.finrank ℝ F : ℝ) * |Real.log x|) := by
        apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
        nlinarith [abs_nonneg (Real.log x)]

/-- The normalized absolute value of a singleton Levi coordinate. -/
theorem normalizedDeterminantAbs_singletonLevi (a : Fin N → Fˣ) (l : Fin N) :
    ((normalizedDeterminantAbs F ((singletons N).size l) (singletonLevi F a l) : ℝ≥0ˣ) : ℝ) =
      ‖(a l : F)‖ ^ Module.finrank ℝ F := by
  rw [normalizedDeterminantAbs_apply, BorelFlatWeight.det_eq_entry]
  rfl

section PrincipalSeriesBound

variable {π : Blocks F (singletons N)}

/-- A `K`-finite vector of a principal series induced from characters `χ_l` of polynomial growth
`‖χ_l(t)‖ ≤ C ‖t‖^{α_l}` is bounded by a multiple of the Borel weight with exponents
`Re s_l + ρ_l` and `|α_l|`. -/
theorem exists_norm_le_borelWeight
    (χ : ∀ l, Langlands.GeneralLinear ((singletons N).size l) F → ℂ) (hχ1 : ∀ l, χ l 1 = 1)
    (hχ : ∀ l, ∀ φ ∈ (π l).KFinite, ∃ c : ℂ, φ = c • χ l)
    {Cχ : ℝ} {α : Fin N → ℝ}
    (hgrowth : ∀ (a : Fin N → Fˣ) l, ‖χ l (singletonLevi F a l)‖ ≤ Cχ * ‖(a l : F)‖ ^ α l)
    {s : Fin (singletons N).length → ℂ} {f : Langlands.GeneralLinear N F → ℂ}
    (hf : f ∈ inducedKFinite π s) :
    ∃ C, ∀ g, ‖f g‖ ≤ C * borelWeight
      (fun l => (s l).re + blockHalfExponent (singletons N).size l) (fun l => |α l|) g := by
  obtain ⟨Cf, hCf⟩ := ((isCompact_unitaryCompact_set F N).image
    hf.1.1.continuous.norm).bddAbove
  set C' := max Cχ 0 with hC'
  refine ⟨max Cf 0 * C' ^ N, fun g => ?_⟩
  obtain ⟨a, u, k, hk, rfl⟩ :=
    PrincipalSeries.exists_diagonalUnits_mul_upperUnipotent_mul_unitaryCompact g
  have hu : (u : Langlands.GeneralLinear N F) ∈ (singletons N).unipotentSubgroup F := by
    rw [singletons_unipotentSubgroup]
    exact u.2
  have hval := PrincipalSeries.apply_leviEmbedding_mul_mul χ hχ1 hχ hf (singletonLevi F a) hu hk
  rw [leviEmbedding_singletonLevi] at hval
  rw [hval, borelWeight, Real.exp_sum]
  have hL : ∀ l, BorelFlatWeight.logWeight l
      (Iwasawa.diagonalUnits a * (u : Langlands.GeneralLinear N F) * k) =
      (Module.finrank ℝ F : ℝ) * Real.log ‖(a l : F)‖ :=
    logWeight_diagonalUnits_mul a u.2 hk
  simp_rw [hL]
  have hfk : ‖f k‖ ≤ max Cf 0 := (hCf ⟨k, hk, rfl⟩).trans (le_max_left _ _)
  have hper : ∀ l : Fin N,
      ‖((((normalizedDeterminantAbs F ((singletons N).size l) (singletonLevi F a l) :
        ℝ≥0ˣ) : ℝ≥0) : ℝ) : ℂ) ^ (s l + (blockHalfExponent (singletons N).size l : ℂ))‖ *
        ‖χ l (singletonLevi F a l)‖ ≤
      C' * Real.exp (((s l).re + blockHalfExponent (singletons N).size l) *
          ((Module.finrank ℝ F : ℝ) * Real.log ‖(a l : F)‖) +
        |α l| * |(Module.finrank ℝ F : ℝ) * Real.log ‖(a l : F)‖|) := by
    intro l
    have hx : 0 < ‖(a l : F)‖ := norm_pos_iff.mpr (a l).ne_zero
    have hnd := normalizedDeterminantAbs_singletonLevi a l
    have hpos : (0 : ℝ) < ((normalizedDeterminantAbs F ((singletons N).size l)
        (singletonLevi F a l) : ℝ≥0ˣ) : ℝ≥0) := by
      rw [hnd]
      exact pow_pos hx _
    rw [Complex.norm_cpow_eq_rpow_re_of_pos hpos]
    change ((normalizedDeterminantAbs F ((singletons N).size l)
        (singletonLevi F a l) : ℝ≥0ˣ) : ℝ) ^ _ * _ ≤ _
    rw [hnd, Real.rpow_def_of_pos (pow_pos hx _), Real.log_pow, Real.exp_add]
    have hre : (s l + (blockHalfExponent (singletons N).size l : ℂ)).re =
        (s l).re + blockHalfExponent (singletons N).size l := by simp
    rw [hre]
    have hχb : ‖χ l (singletonLevi F a l)‖ ≤
        C' * Real.exp (|α l| * |(Module.finrank ℝ F : ℝ) * Real.log ‖(a l : F)‖|) :=
      (hgrowth a l).trans (mul_le_mul (le_max_left _ _) (rpow_le_exp_abs_log hx (α l))
        (Real.rpow_nonneg hx.le _) (le_max_right _ _))
    calc Real.exp ((Module.finrank ℝ F : ℝ) * Real.log ‖(a l : F)‖ *
          ((s l).re + blockHalfExponent (singletons N).size l)) * ‖χ l (singletonLevi F a l)‖
        ≤ Real.exp ((Module.finrank ℝ F : ℝ) * Real.log ‖(a l : F)‖ *
          ((s l).re + blockHalfExponent (singletons N).size l)) *
          (C' * Real.exp (|α l| * |(Module.finrank ℝ F : ℝ) * Real.log ‖(a l : F)‖|)) :=
          mul_le_mul_of_nonneg_left hχb (Real.exp_pos _).le
      _ = _ := by ring_nf
  rw [norm_mul, norm_mul, inducingCharacter, norm_prod, norm_prod, ← Finset.prod_mul_distrib]
  calc (∏ l, ‖((((normalizedDeterminantAbs F ((singletons N).size l) (singletonLevi F a l) :
        ℝ≥0ˣ) : ℝ≥0) : ℝ) : ℂ) ^ (s l + (blockHalfExponent (singletons N).size l : ℂ))‖ *
        ‖χ l (singletonLevi F a l)‖) * ‖f k‖
      ≤ (∏ l : Fin N, C' * Real.exp (((s l).re + blockHalfExponent (singletons N).size l) *
          ((Module.finrank ℝ F : ℝ) * Real.log ‖(a l : F)‖) +
        |α l| * |(Module.finrank ℝ F : ℝ) * Real.log ‖(a l : F)‖|)) * max Cf 0 := by
        apply mul_le_mul _ hfk (norm_nonneg _)
        · exact Finset.prod_nonneg fun l _ =>
            mul_nonneg (le_max_right _ _) (Real.exp_pos _).le
        · exact Finset.prod_le_prod₀ (fun l _ => mul_nonneg (norm_nonneg _) (norm_nonneg _))
            fun l _ => hper l
    _ = _ := by
        rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
        ring

end PrincipalSeriesBound

/-- On `y m κ` with `y ∈ K_M`, `m` in the block Levi and `κ ∈ K`, the Borel weight with
exponents `β_{block(l)} + e_l` and `A_l ≥ 0` is bounded by
`∏_i |det m_i|^{β_i} (C ‖m‖_H)^{d ∑_l (|e_l| + A_l)}`, with `C` depending only on `N`. -/
theorem exists_borelWeight_le (B : BlockShape N) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (β : Fin B.length → ℝ) (e A : Fin N → ℝ), (∀ l, 0 ≤ A l) →
      ∀ (m : B.Levi F) {y κ : Langlands.GeneralLinear N F}, y ∈ compactLevi F B →
        κ ∈ unitaryCompact F N →
        borelWeight (fun l => β (B.coordinateBlock l) + e l) A
            (y * B.leviEmbedding F m * κ) ≤
          (∏ i, ((normalizedDeterminantAbs F (B.size i) (m i) : ℝ≥0ˣ) : ℝ) ^ β i) *
            (C * unitHeight (A := Matrix (Fin N) (Fin N) F) (B.leviEmbedding F m)) ^
              ((Module.finrank ℝ F : ℝ) * ∑ l, (|e l| + A l)) := by
  obtain ⟨CK, hCK1, hCK⟩ := exists_norm_unitaryCompact_le (F := F) N
  refine ⟨CK ^ 3, one_le_pow₀ hCK1, fun β e A hA m y κ hy hκ => ?_⟩
  obtain ⟨k₁, rfl⟩ := hy
  beta_reduce
  set m'' : B.Levi F := fun i => (k₁ i : Langlands.GeneralLinear (B.size i) F) * m i with hm''
  obtain ⟨d, u, k, hu, hk, he, hdet⟩ := exists_blockIwasawa B m''
  have hz : B.leviEmbedding F (fun i => (k₁ i : Langlands.GeneralLinear (B.size i) F)) *
      B.leviEmbedding F m * κ =
      Iwasawa.diagonalUnits (blockDiagonalUnits B d) * u * (k * κ) := by
    rw [← map_mul]
    change B.leviEmbedding F m'' * κ = _
    rw [he]
    group
  have hkκ : k * κ ∈ unitaryCompact F N := mul_mem hk hκ
  set H := unitHeight (A := Matrix (Fin N) (Fin N) F) (B.leviEmbedding F m) with hH
  have hH1 : 1 ≤ H := one_le_unitHeight _
  have hCK0 : 0 ≤ CK := by linarith
  have hCKH : 0 ≤ CK * H := mul_nonneg hCK0 (by linarith)
  have hCKHC : 0 ≤ CK * H * CK := mul_nonneg hCKH hCK0
  set d0 : ℝ := ((Module.finrank ℝ F : ℕ) : ℝ) with hd0
  have hd0pos : 0 < d0 := by linarith [one_le_finrank_real (F := F)]
  -- the logarithmic coordinates
  have hL : ∀ l, BorelFlatWeight.logWeight l
      (B.leviEmbedding F (fun i => (k₁ i : Langlands.GeneralLinear (B.size i) F)) *
        B.leviEmbedding F m * κ) = d0 * Real.log ‖(blockDiagonalUnits B d l : F)‖ := by
    intro l
    rw [hz]
    exact logWeight_diagonalUnits_mul _ hu hkκ l
  -- the torus bounds
  set y := B.leviEmbedding F (fun i => (k₁ i : Langlands.GeneralLinear (B.size i) F)) with hy
  have hyK : y ∈ unitaryCompact F N :=
    PrincipalSeries.leviEmbedding_mem_unitaryCompact _ fun i => (k₁ i).2
  have hzn : ‖((y * B.leviEmbedding F m * κ : Langlands.GeneralLinear N F) :
      Matrix (Fin N) (Fin N) F)‖ ≤ CK * H * CK := by
    rw [Units.val_mul, Units.val_mul]
    refine (norm_mul_le _ _).trans ?_
    refine mul_le_mul ((norm_mul_le _ _).trans ?_) (hCK κ hκ) (norm_nonneg _) hCKH
    exact mul_le_mul (hCK y hyK) (norm_val_le_unitHeight _) (norm_nonneg _) (by linarith)
  have hzinv : ‖(((y * B.leviEmbedding F m * κ)⁻¹ : Langlands.GeneralLinear N F) :
      Matrix (Fin N) (Fin N) F)‖ ≤ CK * H * CK := by
    have hyi : y⁻¹ ∈ unitaryCompact F N := inv_mem hyK
    have hκi : κ⁻¹ ∈ unitaryCompact F N := inv_mem hκ
    rw [mul_inv_rev, mul_inv_rev, ← mul_assoc, Units.val_mul, Units.val_mul]
    refine (norm_mul_le _ _).trans ?_
    refine mul_le_mul ((norm_mul_le _ _).trans ?_) (hCK y⁻¹ hyi) (norm_nonneg _) hCKH
    exact mul_le_mul (hCK κ⁻¹ hκi) (norm_inv_le_unitHeight _) (norm_nonneg _) hCK0
  have hlog : ∀ l, |Real.log ‖(blockDiagonalUnits B d l : F)‖| ≤ Real.log (CK ^ 3 * H) := by
    intro l
    have hx : 0 < ‖(blockDiagonalUnits B d l : F)‖ :=
      norm_pos_iff.mpr (blockDiagonalUnits B d l).ne_zero
    apply abs_log_le_log_of_le hx
    · have h1 := norm_iwasawaDiagonal_le (blockDiagonalUnits B d) (k := k * κ) hu l
      rw [← hz] at h1
      calc ‖(blockDiagonalUnits B d l : F)‖ ≤ (CK * H * CK) * CK :=
            h1.trans (mul_le_mul hzn (hCK _ (inv_mem hkκ)) (norm_nonneg _) hCKHC)
        _ = CK ^ 3 * H := by ring
    · have h2 := norm_inv_iwasawaDiagonal_le (blockDiagonalUnits B d) (k := k * κ) hu l
      rw [← hz] at h2
      rw [← norm_inv]
      calc ‖((blockDiagonalUnits B d l : F))⁻¹‖ ≤ CK * (CK * H * CK) :=
            h2.trans (mul_le_mul (hCK _ hkκ) hzinv (norm_nonneg _) hCK0)
        _ = CK ^ 3 * H := by ring
  -- the determinant identity
  have hdetblock : ∀ i, ∑ q, d0 * Real.log ‖(d i q : F)‖ =
      Real.log ((normalizedDeterminantAbs F (B.size i) (m i) : ℝ≥0ˣ) : ℝ) := by
    intro i
    have hk1 : ‖Matrix.det ((k₁ i : Langlands.GeneralLinear (B.size i) F) :
        Matrix (Fin (B.size i)) (Fin (B.size i)) F)‖ = 1 :=
      CStarRing.norm_of_mem_unitary (Matrix.det_of_mem_unitary (k₁ i).2)
    have h := hdet i
    simp only [hm'', Units.val_mul, Matrix.det_mul, norm_mul, hk1, one_mul] at h
    rw [← Finset.mul_sum, ← Real.log_prod (fun q _ => (norm_pos_iff.mpr (d i q).ne_zero).ne'),
      ← h, normalizedDeterminantAbs_apply, Real.log_pow]
  have hsplit : ∀ g : Fin N → ℝ, ∑ l, g l = ∑ i, ∑ q, g (B.index i q) := by
    intro g
    rw [← B.indexEquiv.sum_comp, Fintype.sum_sigma]
    rfl
  have hcb : ∀ i (q : Fin (B.size i)), B.coordinateBlock (B.index i q) = i := by
    intro i q
    change (B.indexEquiv.symm (B.indexEquiv ⟨i, q⟩)).1 = i
    rw [Equiv.symm_apply_apply]
  -- assemble
  rw [borelWeight]
  simp_rw [hL]
  have hCH : 0 < CK ^ 3 * H := mul_pos (pow_pos (by linarith) 3) (by linarith)
  have hmain : ∑ l, ((β (B.coordinateBlock l) + e l) *
        (d0 * Real.log ‖(blockDiagonalUnits B d l : F)‖) +
        A l * |d0 * Real.log ‖(blockDiagonalUnits B d l : F)‖|) ≤
      ∑ i, β i * Real.log ((normalizedDeterminantAbs F (B.size i) (m i) : ℝ≥0ˣ) : ℝ) +
        d0 * (∑ l, (|e l| + A l)) * Real.log (CK ^ 3 * H) := by
    have h1 : ∑ l, β (B.coordinateBlock l) * (d0 * Real.log ‖(blockDiagonalUnits B d l : F)‖) =
        ∑ i, β i * Real.log ((normalizedDeterminantAbs F (B.size i) (m i) : ℝ≥0ˣ) : ℝ) := by
      rw [hsplit]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp_rw [hcb, blockDiagonalUnits_index]
      rw [← Finset.mul_sum, hdetblock]
    have h2 : ∀ l, e l * (d0 * Real.log ‖(blockDiagonalUnits B d l : F)‖) +
        A l * |d0 * Real.log ‖(blockDiagonalUnits B d l : F)‖| ≤
        d0 * (|e l| + A l) * Real.log (CK ^ 3 * H) := by
      intro l
      have hab : |d0 * Real.log ‖(blockDiagonalUnits B d l : F)‖| ≤
          d0 * Real.log (CK ^ 3 * H) := by
        rw [abs_mul, abs_of_pos hd0pos]
        exact mul_le_mul_of_nonneg_left (hlog l) hd0pos.le
      have he' : e l * (d0 * Real.log ‖(blockDiagonalUnits B d l : F)‖) ≤
          |e l| * |d0 * Real.log ‖(blockDiagonalUnits B d l : F)‖| := by
        rw [← abs_mul]
        exact le_abs_self _
      have h3 : |e l| * |d0 * Real.log ‖(blockDiagonalUnits B d l : F)‖| +
          A l * |d0 * Real.log ‖(blockDiagonalUnits B d l : F)‖| ≤
          |e l| * (d0 * Real.log (CK ^ 3 * H)) + A l * (d0 * Real.log (CK ^ 3 * H)) :=
        add_le_add (mul_le_mul_of_nonneg_left hab (abs_nonneg _))
          (mul_le_mul_of_nonneg_left hab (hA l))
      nlinarith
    calc _ = ∑ l, β (B.coordinateBlock l) * (d0 * Real.log ‖(blockDiagonalUnits B d l : F)‖) +
          ∑ l, (e l * (d0 * Real.log ‖(blockDiagonalUnits B d l : F)‖) +
            A l * |d0 * Real.log ‖(blockDiagonalUnits B d l : F)‖|) := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun l _ => ?_
          ring
      _ ≤ _ := by
          rw [h1]
          refine add_le_add le_rfl ?_
          calc _ ≤ ∑ l, d0 * (|e l| + A l) * Real.log (CK ^ 3 * H) :=
                Finset.sum_le_sum fun l _ => h2 l
            _ = _ := by rw [← Finset.sum_mul, ← Finset.mul_sum]
  refine (Real.exp_le_exp.mpr hmain).trans (le_of_eq ?_)
  rw [Real.exp_add, Real.exp_sum, Real.rpow_def_of_pos hCH]
  congr 1
  · refine Finset.prod_congr rfl fun i _ => ?_
    have hpos : (0 : ℝ) < ((normalizedDeterminantAbs F (B.size i) (m i) : ℝ≥0ˣ) : ℝ) :=
      NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr (normalizedDeterminantAbs F (B.size i) (m i)).ne_zero)
    rw [Real.rpow_def_of_pos hpos, mul_comm]
  · congr 1
    ring

end Langlands.NormalizedIntertwining.Archimedean
