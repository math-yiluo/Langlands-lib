import Langlands.Representation.Jacquet.SlopeDiscriminant
import Langlands.HarmonicAnalysis.UnitConjugation.ConjugationDomainProof

/-! # Block floors of a block-Levi element with ordered eigenvalue slopes

Let `ℓ = (ℓ_1, …, ℓ_r)` lie in a standard block Levi of `GL_n(F)`, for a nonarchimedean local
field `F`, and suppose that over a valued extension a block-Levi element diagonalizes `ℓ`, with
eigenvalue valuations constant on each block and strictly increasing from block to block. For a
uniformizer `ϖ` there are integers `k_1 ≥ k_2 ≥ … ≥ k_r` such that `ϖ^{-k_i} ℓ_i` has integral
characteristic polynomial and determinant of valuation at least that of `ϖ^{n_i}`. Such elements
of `GL_{n_i}(F)` are conjugate into one compact set. See the paired Markdown.
-/

noncomputable section

open Polynomial Topology

namespace Langlands.Jacquet

open Langlands.GeneralLinear Langlands.JacquetLanglands Langlands.HarmonicAnalysis

universe u v

section Integral

variable {E : Type v} [Field E] [ValuativeRel E]

/-- A product of linear factors `X - r x` with integral roots has integral coefficients. -/
theorem valuation_coeff_prod_X_sub_C_le_one {ι : Type*} (s : Finset ι) (r : ι → E)
    (hr : ∀ x ∈ s, ValuativeRel.valuation E (r x) ≤ 1) (k : ℕ) :
    ValuativeRel.valuation E ((∏ x ∈ s, (X - C (r x))).coeff k) ≤ 1 := by
  let S := (ValuativeRel.valuation E).integer
  have hmem : (∏ x ∈ s, (X - C (r x))) ∈ liftsRing S.subtype := by
    refine Subring.prod_mem _ fun x hx => Subring.sub_mem _ ?_ ?_
    · exact (lifts_iff_liftsRing _ _).1 (X_mem_lifts _)
    · exact (lifts_iff_liftsRing _ _).1 (C'_mem_lifts ⟨⟨r x, hr x hx⟩, rfl⟩)
  obtain ⟨y, hy⟩ := (lifts_iff_coeff_lifts _).1 ((lifts_iff_liftsRing _ _).2 hmem) k
  rw [← hy]
  exact y.2

end Integral

section Floor

variable {F : Type u} [Field F] [ValuativeRel F] {E : Type v} [Field E] [ValuativeRel E]

/-- A ring homomorphism compatible with the valuative relations compares valuations. -/
theorem valuation_map_le_iff (φ : F →+* E)
    (hφ : ∀ a b : F, ValuativeRel.vle (φ a) (φ b) ↔ ValuativeRel.vle a b) (a b : F) :
    ValuativeRel.valuation E (φ a) ≤ ValuativeRel.valuation E (φ b) ↔
      ValuativeRel.valuation F a ≤ ValuativeRel.valuation F b := by
  rw [← (ValuativeRel.valuation E).vle_iff_le, hφ, (ValuativeRel.valuation F).vle_iff_le]

/-- If `φ` conjugates `A` to a diagonal matrix with integral entries, the characteristic
polynomial of `A` has integral coefficients. -/
theorem valuation_charpoly_coeff_le_one (φ : F →+* E)
    (hφ : ∀ a b : F, ValuativeRel.vle (φ a) (φ b) ↔ ValuativeRel.vle a b) {s : ℕ}
    (A : GeneralLinear s F) (y : GeneralLinear s E) (r : Fin s → Eˣ)
    (hA : y⁻¹ * Matrix.GeneralLinearGroup.map φ A * y = Iwasawa.diagonalUnits r)
    (hr : ∀ x, ValuativeRel.valuation E (r x : E) ≤ 1) (k : ℕ) :
    ValuativeRel.valuation F ((A : Matrix (Fin s) (Fin s) F).charpoly.coeff k) ≤ 1 := by
  have h1 : ((A : Matrix (Fin s) (Fin s) F).charpoly).map φ = ∏ x, (X - C (r x : E)) := by
    have h := congrArg (fun g : GeneralLinear s E => (g : Matrix (Fin s) (Fin s) E).charpoly) hA
    have hv : ((Matrix.GeneralLinearGroup.map φ A : GeneralLinear s E) :
        Matrix (Fin s) (Fin s) E) = (A : Matrix (Fin s) (Fin s) F).map φ := rfl
    simp only [Units.val_mul, Matrix.coe_units_inv, hv, Matrix.charpoly_units_conj',
      Iwasawa.diagonalUnits_val, Matrix.charpoly_diagonal] at h
    rw [← Matrix.charpoly_map]
    exact h
  have h2 := valuation_coeff_prod_X_sub_C_le_one Finset.univ (fun x => (r x : E))
    (fun x _ => hr x) k
  rw [← h1, coeff_map] at h2
  have h3 : ValuativeRel.valuation E (φ ((A : Matrix (Fin s) (Fin s) F).charpoly.coeff k)) ≤
      ValuativeRel.valuation E (φ 1) := by
    rwa [map_one, map_one]
  simpa using (valuation_map_le_iff φ hφ _ _).1 h3

omit [ValuativeRel F] [ValuativeRel E] in
/-- Multiplying by a scalar multiplies the diagonalized eigenvalues by its image. -/
theorem conj_scalar_mul_eq (φ : F →+* E) {s : ℕ} (A : GeneralLinear s F)
    (y : GeneralLinear s E) (r : Fin s → Eˣ)
    (hA : y⁻¹ * Matrix.GeneralLinearGroup.map φ A * y = Iwasawa.diagonalUnits r) (t : Fˣ) :
    y⁻¹ * Matrix.GeneralLinearGroup.map φ (GeneralLinear.scalar t * A) * y =
      Iwasawa.diagonalUnits fun x => Units.map φ.toMonoidHom t * r x := by
  have hsc : Matrix.GeneralLinearGroup.map φ (GeneralLinear.scalar t : GeneralLinear s F) =
      GeneralLinear.scalar (Units.map φ.toMonoidHom t) := by
    ext i j
    by_cases hij : i = j
    · subst hij
      simp [Matrix.GeneralLinearGroup.coe_scalar, Matrix.scalar_apply]
    · simp [Matrix.GeneralLinearGroup.coe_scalar, Matrix.scalar_apply, hij]
  rw [map_mul, hsc]
  have hcomm : y⁻¹ * (GeneralLinear.scalar (Units.map φ.toMonoidHom t) *
      Matrix.GeneralLinearGroup.map φ A) * y =
      GeneralLinear.scalar (Units.map φ.toMonoidHom t) *
        (y⁻¹ * Matrix.GeneralLinearGroup.map φ A * y) := by
    simp only [mul_assoc]
    rw [← mul_assoc y⁻¹ (GeneralLinear.scalar _),
      ← Matrix.GeneralLinearGroup.scalar_commute, mul_assoc]
  rw [hcomm, hA]
  ext i j
  by_cases hij : i = j
  · subst hij
    simp [Matrix.GeneralLinearGroup.coe_scalar, Matrix.scalar_apply]
  · simp [Matrix.GeneralLinearGroup.coe_scalar, Matrix.scalar_apply, hij]

omit [ValuativeRel F] [ValuativeRel E] in
/-- Under the diagonalization, `φ` maps the determinant to the product of the eigenvalues. -/
theorem map_det_eq_prod_of_conj (φ : F →+* E) {s : ℕ} (A : GeneralLinear s F)
    (y : GeneralLinear s E) (r : Fin s → Eˣ)
    (hA : y⁻¹ * Matrix.GeneralLinearGroup.map φ A * y = Iwasawa.diagonalUnits r) :
    φ ((A : Matrix (Fin s) (Fin s) F).det) = ∏ x, (r x : E) := by
  have h1 := congrArg (fun g : GeneralLinear s E => Matrix.GeneralLinearGroup.det g) hA
  simp only [map_mul, map_inv] at h1
  rw [mul_comm, ← mul_assoc, mul_inv_cancel, one_mul] at h1
  have h2 := congrArg Units.val h1
  rw [Matrix.GeneralLinearGroup.val_det_apply, Matrix.GeneralLinearGroup.val_det_apply,
    Iwasawa.diagonalUnits_val, Matrix.det_diagonal] at h2
  rw [← h2, RingHom.map_det]
  rfl

omit [ValuativeRel F] [ValuativeRel E] in
/-- The determinant of `t · A` is `t ^ s · det A`. -/
theorem det_scalar_mul {s : ℕ} (t : Fˣ) (A : GeneralLinear s F) :
    ((GeneralLinear.scalar t * A : GeneralLinear s F) : Matrix (Fin s) (Fin s) F).det =
      (t : F) ^ s * (A : Matrix (Fin s) (Fin s) F).det := by
  rw [Units.val_mul, Matrix.det_mul, Matrix.GeneralLinearGroup.coe_scalar, Matrix.scalar_apply,
    Matrix.det_diagonal, Finset.prod_const, Finset.card_univ, Fintype.card_fin]

/-- **The floor of one block.** Let `A ∈ GL_s(F)`, `s > 0`, be diagonalized over `E` with
eigenvalues of one common valuation, and let `v(det A) = v(ϖ)^a` for some `ϖ` of valuation
below one. With `k = ⌊a / s⌋`, the matrix `ϖ^{-k} A` has integral characteristic polynomial
and `v(ϖ)^s ≤ v(det(ϖ^{-k} A))`. -/
theorem block_floor (φ : F →+* E)
    (hφ : ∀ a b : F, ValuativeRel.vle (φ a) (φ b) ↔ ValuativeRel.vle a b) {s : ℕ} (hs : 0 < s)
    (A : GeneralLinear s F) (y : GeneralLinear s E) (r : Fin s → Eˣ)
    (hA : y⁻¹ * Matrix.GeneralLinearGroup.map φ A * y = Iwasawa.diagonalUnits r)
    (hr : ∀ x z, ValuativeRel.valuation E (r x : E) = ValuativeRel.valuation E (r z : E))
    (ϖ : Fˣ) (hϖ : ValuativeRel.valuation F (ϖ : F) < 1) (a : ℤ)
    (ha : ValuativeRel.valuation F (A : Matrix (Fin s) (Fin s) F).det =
      ValuativeRel.valuation F (ϖ : F) ^ a) :
    (∀ c, ValuativeRel.valuation F
        (((GeneralLinear.scalar (ϖ ^ (-(a / (s : ℤ)))) * A : GeneralLinear s F) :
          Matrix (Fin s) (Fin s) F).charpoly.coeff c) ≤ 1) ∧
      ValuativeRel.valuation F (ϖ : F) ^ s ≤ ValuativeRel.valuation F
        (((GeneralLinear.scalar (ϖ ^ (-(a / (s : ℤ)))) * A : GeneralLinear s F) :
          Matrix (Fin s) (Fin s) F).det) := by
  set k : ℤ := a / (s : ℤ) with hk
  set t : Fˣ := ϖ ^ (-k) with ht
  set A' : GeneralLinear s F := GeneralLinear.scalar t * A with hA'def
  have hsZ : (0 : ℤ) < s := by exact_mod_cast hs
  have hϖ0 : ValuativeRel.valuation F (ϖ : F) ≠ 0 := (_root_.map_ne_zero _).2 ϖ.ne_zero
  -- The remainder `e = a - s k` lies in `[0, s)`.
  obtain ⟨e, he⟩ : ∃ e : ℕ, (e : ℤ) = a % (s : ℤ) :=
    ⟨(a % (s : ℤ)).toNat, Int.toNat_of_nonneg (Int.emod_nonneg _ hsZ.ne')⟩
  have hes : e < s := by
    have := Int.emod_lt_of_pos a hsZ
    omega
  have hdetA' : ValuativeRel.valuation F (A' : Matrix (Fin s) (Fin s) F).det =
      ValuativeRel.valuation F (ϖ : F) ^ e := by
    rw [hA'def, det_scalar_mul, map_mul, ha, map_pow, ht, Units.val_zpow_eq_zpow_val, map_zpow₀,
      ← zpow_natCast, ← zpow_mul, ← zpow_add₀ hϖ0, ← zpow_natCast, he, Int.emod_def]
    congr 1
    ring
  refine ⟨fun c => ?_, ?_⟩
  · -- The eigenvalues of `A'` are integral.
    have hA'conj := conj_scalar_mul_eq φ A y r hA t
    let r' : Fin s → Eˣ := fun x => Units.map φ.toMonoidHom t * r x
    have hr' : ∀ x z, ValuativeRel.valuation E (r' x : E) =
        ValuativeRel.valuation E (r' z : E) := by
      intro x z
      simp only [r', Units.val_mul, map_mul, hr x z]
    have hprod := map_det_eq_prod_of_conj φ A' y r' hA'conj
    let x₀ : Fin s := ⟨0, hs⟩
    have hpow : ValuativeRel.valuation E (r' x₀ : E) ^ s ≤ 1 := by
      have h1 : ValuativeRel.valuation E (φ (A' : Matrix (Fin s) (Fin s) F).det) ≤
          ValuativeRel.valuation E (φ 1) := by
        rw [valuation_map_le_iff φ hφ, hdetA', map_one]
        exact pow_le_one' hϖ.le e
      rw [hprod, map_one, map_one, map_prod] at h1
      rwa [Finset.prod_congr rfl (fun x _ => hr' x x₀), Finset.prod_const, Finset.card_univ,
        Fintype.card_fin] at h1
    have hx₀ : ValuativeRel.valuation E (r' x₀ : E) ≤ 1 := (pow_le_one_iff hs.ne').1 hpow
    exact valuation_charpoly_coeff_le_one φ hφ A' y r' hA'conj
      (fun x => (hr' x x₀).trans_le hx₀) c
  · rw [hdetA']
    exact pow_le_pow_right_of_le_one' hϖ.le hes.le

/-- **Block floors.** For a block-Levi element `ℓ` whose eigenvalues over `E` have valuations
constant on each block and strictly increasing from block to block, and a uniformizing element
`ϖ`, there are integers `k_i`, weakly decreasing in `i`, such that each `ϖ^{-k_i} ℓ_i` has
integral characteristic polynomial and determinant of valuation at least `v(ϖ)^{n_i}`. -/
theorem exists_blockFloor (φ : F →+* E)
    (hφ : ∀ a b : F, ValuativeRel.vle (φ a) (φ b) ↔ ValuativeRel.vle a b)
    {n : ℕ} (B : BlockShape n) (ℓ : B.Levi F) (h : B.Levi E) (d : Fin n → Eˣ)
    (hd : (B.leviEmbedding E h)⁻¹ * Matrix.GeneralLinearGroup.map φ (B.leviEmbedding F ℓ) *
      B.leviEmbedding E h = Iwasawa.diagonalUnits d)
    (hblock : ∀ x z, B.coordinateBlock x = B.coordinateBlock z →
      ValuativeRel.valuation E (d x : E) = ValuativeRel.valuation E (d z : E))
    (hlt : ∀ x z, B.coordinateBlock x < B.coordinateBlock z →
      ValuativeRel.valuation E (d x : E) < ValuativeRel.valuation E (d z : E))
    (ϖ : Fˣ) (hϖ : Iwasawa.IsUniformizingElement (ValuativeRel.valuation F) ϖ) :
    ∃ k : Fin B.length → ℤ, (∀ i j, i < j → k j ≤ k i) ∧ ∀ i,
      (∀ c, ValuativeRel.valuation F
        (((GeneralLinear.scalar (ϖ ^ (-k i)) * ℓ i : GeneralLinear (B.size i) F) :
          Matrix (Fin (B.size i)) (Fin (B.size i)) F).charpoly.coeff c) ≤ 1) ∧
      ValuativeRel.valuation F (ϖ : F) ^ B.size i ≤ ValuativeRel.valuation F
        (((GeneralLinear.scalar (ϖ ^ (-k i)) * ℓ i : GeneralLinear (B.size i) F) :
          Matrix (Fin (B.size i)) (Fin (B.size i)) F).det) := by
  classical
  let e := B.indexEquiv
  let t : ∀ i : Fin B.length, Fin (B.size i) → Eˣ := fun i j => d (e ⟨i, j⟩)
  have hconj : ∀ i, (h i)⁻¹ * Matrix.GeneralLinearGroup.map φ (ℓ i) * h i =
      Iwasawa.diagonalUnits (t i) := conj_block_eq_diagonalUnits B φ ℓ h d hd
  have hcb : ∀ i j, B.coordinateBlock (e ⟨i, j⟩) = i := fun i j => by
    simp only [BlockShape.coordinateBlock, e, Equiv.symm_apply_apply]
  have ht_eq : ∀ i j j', ValuativeRel.valuation E (t i j : E) =
      ValuativeRel.valuation E (t i j' : E) := fun i j j' =>
    hblock _ _ (by rw [hcb, hcb])
  have ht_lt : ∀ i i' j j', i < i' → ValuativeRel.valuation E (t i j : E) <
      ValuativeRel.valuation E (t i' j' : E) := fun i i' j j' hii' =>
    hlt _ _ (by rw [hcb, hcb]; exact hii')
  have hdet0 : ∀ i, (ℓ i : Matrix (Fin (B.size i)) (Fin (B.size i)) F).det ≠ 0 := fun i =>
    (Matrix.GeneralLinearGroup.det (ℓ i)).ne_zero
  choose a ha using fun i => hϖ.2 _ (hdet0 i)
  refine ⟨fun i => a i / (B.size i : ℤ), fun i i' hii' => ?_, fun i =>
    block_floor φ hφ (B.positive i) (ℓ i) (h i) (t i) (hconj i) (ht_eq i) ϖ hϖ.1 (a i) (ha i)⟩
  -- Monotonicity of the floors.
  have hsi : (0 : ℤ) < B.size i := by exact_mod_cast B.positive i
  have hsi' : (0 : ℤ) < B.size i' := by exact_mod_cast B.positive i'
  let j₀ : Fin (B.size i) := ⟨0, B.positive i⟩
  let j₀' : Fin (B.size i') := ⟨0, B.positive i'⟩
  have hdetv : ∀ i (j : Fin (B.size i)),
      ValuativeRel.valuation E (φ (ℓ i : Matrix (Fin (B.size i)) (Fin (B.size i)) F).det) =
        ValuativeRel.valuation E (t i j : E) ^ B.size i := by
    intro i j
    rw [map_det_eq_prod_of_conj φ (ℓ i) (h i) (t i) (hconj i), map_prod,
      Finset.prod_congr rfl (fun x _ => ht_eq i x j), Finset.prod_const, Finset.card_univ,
      Fintype.card_fin]
  -- `v(det ℓ_i)^{n_{i'}} < v(det ℓ_{i'})^{n_i}`.
  have hE : ValuativeRel.valuation E
        (φ ((ℓ i : Matrix (Fin (B.size i)) (Fin (B.size i)) F).det ^ B.size i')) <
      ValuativeRel.valuation E
        (φ ((ℓ i' : Matrix (Fin (B.size i')) (Fin (B.size i')) F).det ^ B.size i)) := by
    rw [map_pow, map_pow, map_pow, map_pow, hdetv i j₀, hdetv i' j₀', ← pow_mul, ← pow_mul,
      mul_comm (B.size i')]
    exact pow_lt_pow_left₀ (ht_lt i i' j₀ j₀' hii') zero_le
      (Nat.mul_ne_zero (B.positive i).ne' (B.positive i').ne')
  have hF : ValuativeRel.valuation F
        ((ℓ i : Matrix (Fin (B.size i)) (Fin (B.size i)) F).det ^ B.size i') <
      ValuativeRel.valuation F
        ((ℓ i' : Matrix (Fin (B.size i')) (Fin (B.size i')) F).det ^ B.size i) := by
    rw [lt_iff_not_ge, ← valuation_map_le_iff φ hφ, ← lt_iff_not_ge]
    exact hE
  rw [map_pow, map_pow, ha, ha, ← zpow_natCast, ← zpow_natCast, ← zpow_mul, ← zpow_mul] at hF
  have hanti := zpow_right_strictAnti₀ (Iwasawa.valuation_pos (ValuativeRel.valuation F) ϖ) hϖ.1
  have hlt' : a i' * (B.size i : ℤ) < a i * (B.size i' : ℤ) := hanti.lt_iff_gt.1 hF
  have hfl : a i' / (B.size i' : ℤ) * (B.size i' : ℤ) ≤ a i' := Int.ediv_mul_le _ hsi'.ne'
  change a i' / (B.size i' : ℤ) ≤ a i / (B.size i : ℤ)
  rw [Int.le_ediv_iff_mul_le hsi]
  nlinarith

omit [ValuativeRel F] [ValuativeRel E] in
/-- If `x` conjugates `ℓ` inside the block Levi, the conjugated element is diagonalized by
the correspondingly translated block-Levi element over `E`, with the same eigenvalues. -/
theorem conj_leviEmbedding_conj (φ : F →+* E) {n : ℕ} (B : BlockShape n) (ℓ : B.Levi F)
    (h : B.Levi E) (d : Fin n → Eˣ)
    (hd : (B.leviEmbedding E h)⁻¹ * Matrix.GeneralLinearGroup.map φ (B.leviEmbedding F ℓ) *
      B.leviEmbedding E h = Iwasawa.diagonalUnits d) (x : B.Levi F) :
    (B.leviEmbedding E ((fun i => Matrix.GeneralLinearGroup.map φ (x i))⁻¹ * h))⁻¹ *
        Matrix.GeneralLinearGroup.map φ (B.leviEmbedding F (x⁻¹ * ℓ * x)) *
        B.leviEmbedding E ((fun i => Matrix.GeneralLinearGroup.map φ (x i))⁻¹ * h) =
      Iwasawa.diagonalUnits d := by
  rw [← hd]
  have hx : B.leviEmbedding E (fun i => Matrix.GeneralLinearGroup.map φ (x i)) =
      Matrix.GeneralLinearGroup.map φ (B.leviEmbedding F x) := (map_leviEmbedding φ B x).symm
  simp only [map_mul, map_inv, hx]
  group

end Floor

section Compact

variable (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]

/-- One compact subset of `GL_s(F)` contains a conjugate of every element with integral
characteristic polynomial whose determinant has valuation at least that of a fixed `r ≠ 0`. -/
theorem exists_isCompact_conj_of_charpoly (s : ℕ) {r : F} (hr : r ≠ 0) :
    ∃ Ω : Set (GeneralLinear s F), IsCompact Ω ∧
      ∀ g : GeneralLinear s F,
        (∀ i, ValuativeRel.valuation F ((g : Matrix (Fin s) (Fin s) F).charpoly.coeff i) ≤ 1) →
        ValuativeRel.valuation F r ≤
          ValuativeRel.valuation F (g : Matrix (Fin s) (Fin s) F).det →
        ∃ x : GeneralLinear s F, x⁻¹ * g * x ∈ Ω := by
  classical
  let _ : NontriviallyNormedField F := LocalGalois.localNormedField F
  have _ : CompleteSpace F := LocalGalois.localNormedField_complete F
  have _ : IsUltrametricDist F := LocalGalois.localNormedField_ultrametric F
  obtain ⟨K, hK, hconj⟩ :=
    ConjugationDomain.exists_isCompact_conj_of_integral F (Matrix (Fin s) (Fin s) F)
  let S : Set (Matrix (Fin s) (Fin s) F) := K ∩ {M | ‖r‖ ≤ ‖M.det‖}
  have hS : IsCompact S :=
    hK.inter_right (isClosed_le continuous_const (continuous_id.matrix_det.norm))
  have hdet : ∀ M ∈ S, M.det ≠ 0 := fun M hM h0 => by
    have h := hM.2
    simp only [Set.mem_ofPred_eq, h0, norm_zero] at h
    exact hr (norm_le_zero_iff.1 h)
  have hinv : ContinuousOn (fun M : Matrix (Fin s) (Fin s) F => M⁻¹) S := fun M hM =>
    (continuousAt_matrix_inv M (by
      rw [Ring.inverse_eq_inv']
      exact continuousAt_inv₀ (hdet M hM))).continuousWithinAt
  let T : Set (Matrix (Fin s) (Fin s) F) := (fun M : Matrix (Fin s) (Fin s) F => M⁻¹) '' S
  have hT : IsCompact T := hS.image_of_continuousOn hinv
  let Ω : Set (GeneralLinear s F) :=
    Units.embedProduct (Matrix (Fin s) (Fin s) F) ⁻¹' (S ×ˢ (MulOpposite.unop ⁻¹' T))
  have hΩ : IsCompact Ω :=
    Units.isClosedEmbedding_embedProduct.isCompact_preimage
      (hS.prod ((MulOpposite.opHomeomorph.isCompact_preimage
        (s := MulOpposite.unop ⁻¹' T)).mp hT))
  refine ⟨Ω, hΩ, fun g hcoeff hdetg => ?_⟩
  obtain ⟨u, hu⟩ := hconj (g : Matrix (Fin s) (Fin s) F) (g : Matrix (Fin s) (Fin s) F).charpoly
    (Matrix.charpoly_monic _) (fun i => by
      have h := (LocalGalois.localNormedField_le F _ 1).2 (by simpa using hcoeff i)
      rwa [norm_one] at h)
    (Matrix.aeval_self_charpoly _)
  refine ⟨u⁻¹, ?_⟩
  have hval : ((u⁻¹⁻¹ * g * u⁻¹ : GeneralLinear s F) : Matrix (Fin s) (Fin s) F) =
      UnitConjugation.conjugationHomeomorph u (g : Matrix (Fin s) (Fin s) F) := by
    rw [UnitConjugation.conjugationHomeomorph_apply, inv_inv]
    rfl
  have hmemS : ((u⁻¹⁻¹ * g * u⁻¹ : GeneralLinear s F) : Matrix (Fin s) (Fin s) F) ∈ S := by
    refine ⟨hval ▸ hu, ?_⟩
    change ‖r‖ ≤ ‖Matrix.det ((u⁻¹⁻¹ * g * u⁻¹ : GeneralLinear s F) :
      Matrix (Fin s) (Fin s) F)‖
    rw [hval, UnitConjugation.conjugationHomeomorph_apply, Matrix.det_units_conj]
    exact (LocalGalois.localNormedField_le F _ _).2 hdetg
  refine ⟨hmemS, ?_⟩
  refine ⟨_, hmemS, ?_⟩
  change ((u⁻¹⁻¹ * g * u⁻¹ : GeneralLinear s F) : Matrix (Fin s) (Fin s) F)⁻¹ =
    (((u⁻¹⁻¹ * g * u⁻¹)⁻¹ : GeneralLinear s F) : Matrix (Fin s) (Fin s) F)
  rw [Matrix.coe_units_inv]

end Compact

/-- **Compact block floors.** Let `F` be a nonarchimedean local field with uniformizing element
`ϖ` and `B` a block shape of `n`. There are compact sets `Ω_i ⊆ GL_{n_i}(F)` with the following
property. Let `ℓ` be an element of the block Levi over `F` and suppose that a block-Levi element
`h` over a valued field `E`, for a ring homomorphism `φ : F → E` compatible with the valuative
relations, conjugates `φ(ℓ)` to `diag(d)`, where the valuations of the `d x` are equal within
each block and strictly increase from each block to every later block. Then there are `x` in
the block Levi over `F` and integers `k_1 ≥ k_2 ≥ …` with `ϖ^{-k_i} x_i⁻¹ ℓ_i x_i ∈ Ω_i` for
every block `i`. -/
def SlopeFloorStatement : Prop :=
  ∀ (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] (ϖ : Fˣ),
    Iwasawa.IsUniformizingElement (ValuativeRel.valuation F) ϖ →
    ∀ {n : ℕ} (B : BlockShape n), ∃ Ω : ∀ i : Fin B.length, Set (GeneralLinear (B.size i) F),
      (∀ i, IsCompact (Ω i)) ∧
      ∀ (E : Type v) [Field E] [ValuativeRel E] (φ : F →+* E),
        (∀ a b : F, ValuativeRel.vle (φ a) (φ b) ↔ ValuativeRel.vle a b) →
        ∀ (ℓ : B.Levi F) (h : B.Levi E) (d : Fin n → Eˣ),
          (B.leviEmbedding E h)⁻¹ * Matrix.GeneralLinearGroup.map φ (B.leviEmbedding F ℓ) *
            B.leviEmbedding E h = Iwasawa.diagonalUnits d →
          (∀ x z, B.coordinateBlock x = B.coordinateBlock z →
            ValuativeRel.valuation E (d x : E) = ValuativeRel.valuation E (d z : E)) →
          (∀ x z, B.coordinateBlock x < B.coordinateBlock z →
            ValuativeRel.valuation E (d x : E) < ValuativeRel.valuation E (d z : E)) →
          ∃ (x : B.Levi F) (k : Fin B.length → ℤ), (∀ i j, i < j → k j ≤ k i) ∧
            ∀ i, GeneralLinear.scalar (ϖ ^ (-k i)) * ((x i)⁻¹ * ℓ i * x i) ∈ Ω i

/-- Compact block floors exist. -/
theorem slopeFloor : SlopeFloorStatement.{u, v} := by
  intro F _ _ _ _ ϖ hϖ n B
  have hr : ∀ i : Fin B.length, ((ϖ : F) ^ B.size i) ≠ 0 := fun i => pow_ne_zero _ ϖ.ne_zero
  choose Ω hΩ hconj using fun i : Fin B.length =>
    exists_isCompact_conj_of_charpoly F (B.size i) (hr i)
  refine ⟨Ω, hΩ, fun E _ _ φ hφ ℓ h d hd hblock hlt => ?_⟩
  obtain ⟨k, hk, hfloor⟩ := exists_blockFloor φ hφ B ℓ h d hd hblock hlt ϖ hϖ
  choose x hx using fun i => hconj i _ (hfloor i).1 (by rw [map_pow]; exact (hfloor i).2)
  refine ⟨x, k, hk, fun i => ?_⟩
  have hcomm : GeneralLinear.scalar (ϖ ^ (-k i)) * ((x i)⁻¹ * ℓ i * x i) =
      (x i)⁻¹ * (GeneralLinear.scalar (ϖ ^ (-k i)) * ℓ i) * x i := by
    rw [← mul_assoc, ← mul_assoc, Matrix.GeneralLinearGroup.scalar_commute]
    simp only [mul_assoc]
  rw [hcomm]
  exact hx i

end Langlands.Jacquet
