import Langlands.BaseChange.GeneralLinearSchwartzWeights
import Langlands.BaseChange.RegularCyclicBasis
import Langlands.BaseChange.RegularEllipticOpen
import Langlands.Group.GL.LocalFieldTopology
import Langlands.HarmonicAnalysis.HarishChandraSchwartz.OppositeUnipotentDisplacement
import Langlands.Representation.Plancherel.FieldUnitsTopologyProof
import Langlands.JacquetLanglands.RegularElliptic

/-! # Conjugates of compact sets of regular elliptic elements of `GL_n` -/

noncomputable section

open Filter Topology Matrix Polynomial

namespace Langlands.BaseChange

universe u

section Determinant

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]

/-- A determinant is bounded by the `m`-th power of a bound for its entries. -/
theorem residueNormalizedAbsoluteValue_det_le_pow {m : ℕ} (A : Matrix (Fin m) (Fin m) F)
    {C : ℝ} (hC : 0 ≤ C) (h : ∀ i j, LocalField.residueNormalizedAbsoluteValue F (A i j) ≤ C) :
    LocalField.residueNormalizedAbsoluteValue F A.det ≤ C ^ m := by
  classical
  rw [Matrix.det_apply]
  refine residueNormalizedAbsoluteValue_sum_le _ _ (pow_nonneg hC m) fun σ _ => ?_
  have hprod : LocalField.residueNormalizedAbsoluteValue F (∏ i, A (σ i) i) ≤ C ^ m := by
    rw [map_prod]
    calc ∏ i, LocalField.residueNormalizedAbsoluteValue F (A (σ i) i)
        ≤ ∏ _i : Fin m, C :=
          Finset.prod_le_prod₀ (fun i _ => AbsoluteValue.nonneg _ _) fun i _ => h _ _
      _ = C ^ m := by simp
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with hs | hs
  · rw [hs, one_smul]
    exact hprod
  · rw [hs, Units.neg_smul, one_smul, AbsoluteValue.map_neg]
    exact hprod

/-- The entries of the inverse of an invertible matrix are bounded by the inverse absolute value
of its determinant times a power of a bound for its entries. -/
theorem residueNormalizedAbsoluteValue_inv_apply_le {m : ℕ} (A : Matrix (Fin m) (Fin m) F)
    {C : ℝ} (hC : 1 ≤ C)
    (h : ∀ i j, LocalField.residueNormalizedAbsoluteValue F (A i j) ≤ C) (i j : Fin m) :
    LocalField.residueNormalizedAbsoluteValue F (A⁻¹ i j) ≤
      (LocalField.residueNormalizedAbsoluteValue F A.det)⁻¹ * C ^ m := by
  classical
  rw [Matrix.inv_def, Matrix.smul_apply, smul_eq_mul, AbsoluteValue.map_mul,
    Ring.inverse_eq_inv', map_inv₀]
  refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr (AbsoluteValue.nonneg _ _))
  rw [Matrix.adjugate_apply]
  refine residueNormalizedAbsoluteValue_det_le_pow _ (zero_le_one.trans hC) fun k l => ?_
  by_cases hk : k = j
  · subst hk
    rw [Matrix.updateRow_self]
    by_cases hl : l = i
    · subst hl
      simpa using hC
    · simp [hl, zero_le_one.trans hC]
  · rw [Matrix.updateRow_ne hk]
    exact h k l

end Determinant

section CyclicBasis

variable {K : Type*} [Field K] {n : ℕ}

/-- Conjugation moves a cyclic basis by left multiplication. -/
theorem cyclicBasisMatrix_conj (g x : GeneralLinear n K) (v : Fin n → K) :
    cyclicBasisMatrix ((g * x * g⁻¹ : GeneralLinear n K) : Matrix (Fin n) (Fin n) K)
        ((g : Matrix (Fin n) (Fin n) K) *ᵥ v) =
      (g : Matrix (Fin n) (Fin n) K) * cyclicBasisMatrix (x : Matrix (Fin n) (Fin n) K) v := by
  ext i j
  have hpow : ((g * x * g⁻¹ : GeneralLinear n K) : Matrix (Fin n) (Fin n) K) ^ (j : ℕ) =
      (g : Matrix (Fin n) (Fin n) K) * (x : Matrix (Fin n) (Fin n) K) ^ (j : ℕ) *
        ((g⁻¹ : GeneralLinear n K) : Matrix (Fin n) (Fin n) K) := by
    rw [← Units.val_pow_eq_pow_val, conj_pow, Units.val_mul, Units.val_mul,
      Units.val_pow_eq_pow_val]
  have hcancel : (g : Matrix (Fin n) (Fin n) K) * (x : Matrix (Fin n) (Fin n) K) ^ (j : ℕ) *
      ((g⁻¹ : GeneralLinear n K) : Matrix (Fin n) (Fin n) K) * (g : Matrix (Fin n) (Fin n) K) =
      (g : Matrix (Fin n) (Fin n) K) * (x : Matrix (Fin n) (Fin n) K) ^ (j : ℕ) := by
    rw [mul_assoc _ ((g⁻¹ : GeneralLinear n K) : Matrix (Fin n) (Fin n) K), Units.inv_mul,
      mul_one]
  change ((((g * x * g⁻¹ : GeneralLinear n K) : Matrix (Fin n) (Fin n) K) ^ (j : ℕ)) *ᵥ
      ((g : Matrix (Fin n) (Fin n) K) *ᵥ v)) i = _
  rw [hpow, mulVec_mulVec, hcancel, ← mulVec_mulVec, Matrix.mul_apply]
  simp only [mulVec, dotProduct, cyclicBasisMatrix, Matrix.of_apply]

/-- For a matrix with irreducible characteristic polynomial, every nonzero vector is cyclic. -/
theorem isUnit_cyclicBasisMatrix_of_irreducible {A : Matrix (Fin n) (Fin n) K}
    (hA : Irreducible A.charpoly) {v : Fin n → K} (hv : v ≠ 0) :
    IsUnit (cyclicBasisMatrix A v) := by
  classical
  rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]
  intro hdet
  obtain ⟨c, hc, hcv⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
  let p : K[X] := ((degreeLTEquiv K n).symm c : K[X])
  have hp0 : p ≠ 0 := by
    intro h
    apply hc
    have h' : (degreeLTEquiv K n).symm c = 0 := Subtype.ext h
    have := congrArg (degreeLTEquiv K n) h'
    rwa [LinearEquiv.apply_symm_apply, map_zero] at this
  have hpdeg : p.degree < n := mem_degreeLT.mp ((degreeLTEquiv K n).symm c).2
  have hpn : p.natDegree < n := (natDegree_lt_iff_degree_lt hp0).mpr hpdeg
  have hcoeff : ∀ i : Fin n, p.coeff i = c i := fun i =>
    congrFun ((degreeLTEquiv K n).apply_symm_apply c) i
  have hkey : aeval A p *ᵥ v = 0 := by
    rw [aeval_eq_sum_range' hpn, sum_mulVec, ← hcv,
      ← Fin.sum_univ_eq_sum_range (fun k => (p.coeff k • A ^ k) *ᵥ v) n]
    ext i
    simp only [smul_mulVec, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, hcoeff, mulVec,
      dotProduct, cyclicBasisMatrix, Matrix.of_apply]
    exact Finset.sum_congr rfl fun k _ => mul_comm _ _
  have hdeg : A.charpoly.natDegree = n := by simp
  have hndvd : ¬A.charpoly ∣ p := by
    intro hd
    have := Polynomial.natDegree_le_of_dvd hd hp0
    omega
  obtain ⟨a, b, hab⟩ := hA.coprime_iff_not_dvd.mpr hndvd
  have h1 : aeval A b * aeval A p = 1 := by
    have := congrArg (aeval A) hab
    rwa [map_add, map_mul, map_mul, Matrix.aeval_self_charpoly, mul_zero, zero_add,
      map_one] at this
  apply hv
  calc v = (1 : Matrix (Fin n) (Fin n) K) *ᵥ v := (one_mulVec v).symm
    _ = (aeval A b * aeval A p) *ᵥ v := by rw [h1]
    _ = aeval A b *ᵥ (aeval A p *ᵥ v) := (mulVec_mulVec _ _ _).symm
    _ = 0 := by rw [hkey, mulVec_zero]

end CyclicBasis

section Compact

variable (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] (n : ℕ)

/-- The elements of `GL_n(F)` whose matrix and inverse matrix have entries of absolute value at
most `M` form a compact set. -/
theorem isCompact_generalLinear_entry_le (M : ℝ) :
    IsCompact {g : GeneralLinear n F | ∀ i j,
      LocalField.residueNormalizedAbsoluteValue F ((g : Matrix (Fin n) (Fin n) F) i j) ≤ M ∧
      LocalField.residueNormalizedAbsoluteValue F
        (((g⁻¹ : GeneralLinear n F) : Matrix (Fin n) (Fin n) F) i j) ≤ M} := by
  have := LocalFieldTopology.t2Space F
  let B : Set (Matrix (Fin n) (Fin n) F) :=
    Set.pi Set.univ fun _ => Set.pi Set.univ fun _ =>
      {x | LocalField.residueNormalizedAbsoluteValue F x ≤ M}
  have hB : IsCompact B := isCompact_univ_pi fun _ =>
    isCompact_univ_pi fun _ => LocalField.isCompact_residueNormalizedAbsoluteValue_le F M
  have he : Topology.IsClosedEmbedding (Units.embedProduct (Matrix (Fin n) (Fin n) F)) :=
    Units.isClosedEmbedding_embedProduct
  have hc := Plancherel.continuous_residueNormalizedAbsoluteValue F
  refine (he.isCompact_preimage
    (hB.prod (hB.image MulOpposite.opHomeomorph.continuous))).of_isClosed_subset ?_ ?_
  · simp only [Set.ofPred_forall]
    refine isClosed_iInter fun i => isClosed_iInter fun j => IsClosed.inter ?_ ?_
    · exact isClosed_le (hc.comp (Units.continuous_val.matrix_elem i j)) continuous_const
    · exact isClosed_le (hc.comp ((Units.continuous_val.comp continuous_inv).matrix_elem i j))
        continuous_const
  · intro g hg
    refine ⟨?_, ?_⟩
    · exact Set.mem_univ_pi.mpr fun i => Set.mem_univ_pi.mpr fun j => (hg i j).1
    · exact ⟨((g⁻¹ : GeneralLinear n F) : Matrix (Fin n) (Fin n) F),
        Set.mem_univ_pi.mpr fun i => Set.mem_univ_pi.mpr fun j => (hg i j).2, rfl⟩

/-- The coefficients of the characteristic polynomial are continuous on `GL_n(F)`. -/
theorem continuous_generalLinear_charpoly_coeff (k : ℕ) :
    Continuous fun g : GeneralLinear n F => (g : Matrix (Fin n) (Fin n) F).charpoly.coeff k := by
  have h : (fun M : Matrix (Fin n) (Fin n) F => M.charpoly.coeff k) =
      fun M => MvPolynomial.eval (fun ij : Fin n × Fin n => M ij.1 ij.2)
        (MvPolynomial.map (Int.castRingHom F) ((Matrix.charpoly.univ ℤ (Fin n)).coeff k)) := by
    funext M
    rw [MvPolynomial.eval_map, ← MvPolynomial.coe_eval₂Hom,
      Matrix.charpoly.univ_coeff_eval₂Hom]
    rfl
  have hM : Continuous fun M : Matrix (Fin n) (Fin n) F => M.charpoly.coeff k := by
    rw [h]
    exact (MvPolynomial.continuous_eval _).comp
      (continuous_pi fun ij => continuous_id.matrix_elem ij.1 ij.2)
  exact hM.comp Units.continuous_val

/-- The cyclic basis matrix depends continuously on the matrix and the vector. -/
theorem continuous_cyclicBasisMatrix :
    Continuous fun p : Matrix (Fin n) (Fin n) F × (Fin n → F) => cyclicBasisMatrix p.1 p.2 :=
  continuous_pi fun i => continuous_pi fun j =>
    (continuous_apply i).comp ((continuous_fst.pow (j : ℕ)).matrix_mulVec continuous_snd)

end Compact

section Conjugation

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {n : ℕ}

private theorem abs_mul_apply_le {A B : Matrix (Fin n) (Fin n) F} {a b : ℝ} (ha : 0 ≤ a)
    (hb : 0 ≤ b) (hA : ∀ i j, LocalField.residueNormalizedAbsoluteValue F (A i j) ≤ a)
    (hB : ∀ i j, LocalField.residueNormalizedAbsoluteValue F (B i j) ≤ b) (i j : Fin n) :
    LocalField.residueNormalizedAbsoluteValue F ((A * B) i j) ≤ a * b :=
  (le_entryNorm (A * B) i j).trans ((entryNorm_mul_le A B).trans
    (mul_le_mul (entryNorm_le ha hA) (entryNorm_le hb hB) (entryNorm_nonneg _) ha))

/-- On a compact set of pairs where the cyclic basis matrix is invertible, its entries and the
entries of its inverse are uniformly bounded. -/
private theorem exists_cyclicBasis_bounds
    {S : Set (Matrix (Fin n) (Fin n) F × (Fin n → F))} (hS : IsCompact S)
    (hdet : ∀ p ∈ S, (cyclicBasisMatrix p.1 p.2).det ≠ 0) :
    ∃ B : ℝ, 1 ≤ B ∧ ∀ p ∈ S, ∀ i j,
      LocalField.residueNormalizedAbsoluteValue F (cyclicBasisMatrix p.1 p.2 i j) ≤ B ∧
      LocalField.residueNormalizedAbsoluteValue F ((cyclicBasisMatrix p.1 p.2)⁻¹ i j) ≤ B := by
  have hc := Plancherel.continuous_residueNormalizedAbsoluteValue F
  have hK := continuous_cyclicBasisMatrix F n
  let Φ : Matrix (Fin n) (Fin n) F × (Fin n → F) → Fin n → Fin n → ℝ := fun p i j =>
    LocalField.residueNormalizedAbsoluteValue F (cyclicBasisMatrix p.1 p.2 i j)
  have hΦ : Continuous Φ := continuous_pi fun i => continuous_pi fun j =>
    hc.comp ((continuous_apply j).comp ((continuous_apply i).comp hK))
  obtain ⟨C₁, hC₁⟩ := hS.exists_bound_of_continuousOn hΦ.continuousOn
  have hentry : ∀ p ∈ S, ∀ i j,
      LocalField.residueNormalizedAbsoluteValue F (cyclicBasisMatrix p.1 p.2 i j) ≤ max C₁ 1 := by
    intro p hp i j
    have h1 : ‖Φ p i j‖ ≤ ‖Φ p‖ := (norm_le_pi_norm (Φ p i) j).trans (norm_le_pi_norm (Φ p) i)
    rw [Real.norm_eq_abs, abs_of_nonneg (AbsoluteValue.nonneg _ _)] at h1
    exact (h1.trans (hC₁ p hp)).trans (le_max_left _ _)
  rcases S.eq_empty_or_nonempty with hSe | hne
  · exact ⟨1, le_rfl, fun p hp => by simp [hSe] at hp⟩
  have hdc : ContinuousOn
      (fun p : Matrix (Fin n) (Fin n) F × (Fin n → F) =>
        LocalField.residueNormalizedAbsoluteValue F (cyclicBasisMatrix p.1 p.2).det) S :=
    (hc.comp hK.matrix_det).continuousOn
  obtain ⟨p₀, hp₀, hmin⟩ := hS.exists_isMinOn hne hdc
  set δ := LocalField.residueNormalizedAbsoluteValue F (cyclicBasisMatrix p₀.1 p₀.2).det
  have hδ : 0 < δ := AbsoluteValue.pos _ (hdet p₀ hp₀)
  refine ⟨max (max C₁ 1) (δ⁻¹ * max C₁ 1 ^ n), (le_max_right _ _).trans (le_max_left _ _),
    fun p hp i j => ⟨(hentry p hp i j).trans (le_max_left _ _), ?_⟩⟩
  refine ((residueNormalizedAbsoluteValue_inv_apply_le _ (le_max_right C₁ 1)
    (hentry p hp) i j).trans ?_).trans (le_max_right _ _)
  refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg (zero_le_one.trans (le_max_right _ _)) _)
  exact inv_anti₀ hδ (hmin hp)

omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
private theorem charpoly_eq_of_coeff_eq {A B : Matrix (Fin n) (Fin n) F}
    (h : ∀ k : Fin (n + 1), A.charpoly.coeff k = B.charpoly.coeff k) :
    A.charpoly = B.charpoly := by
  ext k
  by_cases hk : k ≤ n
  · exact h ⟨k, Nat.lt_succ_of_le hk⟩
  · rw [coeff_eq_zero_of_natDegree_lt, coeff_eq_zero_of_natDegree_lt] <;>
      simp only [Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin] <;> omega

/-- Harish-Chandra's compactness lemma for `GL_n` (in the form of Kottwitz's Lemma 15.1 for an
elliptic torus): let `C` be a compact set of elements of `GL_n(F)` with irreducible
characteristic polynomials and `M` a real number. There is a compact set `Q` such that whenever
`g x g⁻¹`, with `x ∈ C`, has a matrix and an inverse matrix with entries of absolute value at
most `M`, some central multiple `g z` lies in `Q`. -/
theorem exists_isCompact_conj_entry_le (hn : 0 < n) {C : Set (GeneralLinear n F)}
    (hC : IsCompact C)
    (hCe : ∀ x ∈ C, Irreducible (x : Matrix (Fin n) (Fin n) F).charpoly) (M : ℝ) :
    ∃ Q : Set (GeneralLinear n F), IsCompact Q ∧ ∀ g x : GeneralLinear n F, x ∈ C →
      (∀ i j, LocalField.residueNormalizedAbsoluteValue F
          (((g * x * g⁻¹ : GeneralLinear n F) : Matrix (Fin n) (Fin n) F) i j) ≤ M ∧
        LocalField.residueNormalizedAbsoluteValue F
          ((((g * x * g⁻¹)⁻¹ : GeneralLinear n F) : Matrix (Fin n) (Fin n) F) i j) ≤ M) →
      ∃ z ∈ Subgroup.center (GeneralLinear n F), g * z ∈ Q := by
  classical
  have := LocalFieldTopology.t2Space F
  have hc := Plancherel.continuous_residueNormalizedAbsoluteValue F
  let i₀ : Fin n := ⟨0, hn⟩
  let v₀ : Fin n → F := Pi.single i₀ 1
  have hv₀ : v₀ ≠ 0 := by
    intro h
    have := congrFun h i₀
    simp [v₀] at this
  let coeffs : GeneralLinear n F → (Fin (n + 1) → F) := fun y k =>
    (y : Matrix (Fin n) (Fin n) F).charpoly.coeff k
  have hcoeffs : Continuous coeffs :=
    continuous_pi fun k => continuous_generalLinear_charpoly_coeff F n k
  let D : Set (GeneralLinear n F) := {y | ∀ i j,
      LocalField.residueNormalizedAbsoluteValue F ((y : Matrix (Fin n) (Fin n) F) i j) ≤ M ∧
      LocalField.residueNormalizedAbsoluteValue F
        (((y⁻¹ : GeneralLinear n F) : Matrix (Fin n) (Fin n) F) i j) ≤ M} ∩
    coeffs ⁻¹' (coeffs '' C)
  have hD : IsCompact D := (isCompact_generalLinear_entry_le F n M).inter_right
    ((hC.image hcoeffs).isClosed.preimage hcoeffs)
  have hDirr : ∀ y ∈ D, Irreducible (y : Matrix (Fin n) (Fin n) F).charpoly := by
    rintro y ⟨-, x, hx, hxy⟩
    rw [charpoly_eq_of_coeff_eq (fun k => (congrFun hxy k).symm)]
    exact hCe x hx
  let Sv : Set (Fin n → F) := {w | ∀ j, LocalField.residueNormalizedAbsoluteValue F (w j) ≤ 1} ∩
    ⋃ i, {w | LocalField.residueNormalizedAbsoluteValue F (w i) = 1}
  have hSv : IsCompact Sv := by
    refine (isCompact_univ_pi fun _ =>
      LocalField.isCompact_residueNormalizedAbsoluteValue_le F 1).of_isClosed_subset ?_ ?_
    · refine IsClosed.inter ?_ (isClosed_iUnion_of_finite fun i =>
        isClosed_eq (hc.comp (continuous_apply i)) continuous_const)
      simp only [Set.ofPred_forall]
      exact isClosed_iInter fun j => isClosed_le (hc.comp (continuous_apply j)) continuous_const
    · intro w hw
      exact Set.mem_univ_pi.mpr fun j => hw.1 j
  have hSv0 : ∀ w ∈ Sv, w ≠ 0 := by
    rintro w ⟨-, hw⟩ rfl
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hw
    simp at hi
  let S₁ : Set (Matrix (Fin n) (Fin n) F × (Fin n → F)) :=
    (fun x : GeneralLinear n F => ((x : Matrix (Fin n) (Fin n) F), v₀)) '' C
  have hS₁ : IsCompact S₁ := hC.image (Units.continuous_val.prodMk continuous_const)
  have hS₁det : ∀ p ∈ S₁, (cyclicBasisMatrix p.1 p.2).det ≠ 0 := by
    rintro _ ⟨x, hx, rfl⟩
    exact ((Matrix.isUnit_iff_isUnit_det _).mp
      (isUnit_cyclicBasisMatrix_of_irreducible (hCe x hx) hv₀)).ne_zero
  let S₂ : Set (Matrix (Fin n) (Fin n) F × (Fin n → F)) :=
    (fun p : GeneralLinear n F × (Fin n → F) => ((p.1 : Matrix (Fin n) (Fin n) F), p.2)) ''
      (D ×ˢ Sv)
  have hS₂ : IsCompact S₂ := (hD.prod hSv).image
    ((Units.continuous_val.comp continuous_fst).prodMk continuous_snd)
  have hS₂det : ∀ p ∈ S₂, (cyclicBasisMatrix p.1 p.2).det ≠ 0 := by
    rintro _ ⟨⟨y, w⟩, ⟨hy, hw⟩, rfl⟩
    exact ((Matrix.isUnit_iff_isUnit_det _).mp
      (isUnit_cyclicBasisMatrix_of_irreducible (hDirr y hy) (hSv0 w hw))).ne_zero
  obtain ⟨B₁, hB₁, hb₁⟩ := exists_cyclicBasis_bounds hS₁ hS₁det
  obtain ⟨B₂, hB₂, hb₂⟩ := exists_cyclicBasis_bounds hS₂ hS₂det
  refine ⟨_, isCompact_generalLinear_entry_le F n (B₁ * B₂), ?_⟩
  intro g x hx hb
  set y := g * x * g⁻¹ with hy_def
  have hyD : y ∈ D := by
    refine ⟨hb, x, hx, funext fun k => ?_⟩
    simp only [coeffs, y, Units.val_mul, Matrix.coe_units_inv, Matrix.charpoly_units_conj]
  set u : Fin n → F := (g : Matrix (Fin n) (Fin n) F) *ᵥ v₀ with hu_def
  have hu : u ≠ 0 := by
    intro h0
    apply hv₀
    calc v₀ = (((g⁻¹ : GeneralLinear n F) : Matrix (Fin n) (Fin n) F) *
          (g : Matrix (Fin n) (Fin n) F)) *ᵥ v₀ := by rw [Units.inv_mul, one_mulVec]
      _ = 0 := by rw [← mulVec_mulVec, ← hu_def, h0, mulVec_zero]
  have : Nonempty (Fin n) := ⟨i₀⟩
  obtain ⟨i₁, hi₁⟩ := Finite.exists_max fun j => LocalField.residueNormalizedAbsoluteValue F (u j)
  have hc0 : u i₁ ≠ 0 := by
    intro h0
    apply hu
    funext j
    have := hi₁ j
    rw [h0, map_zero] at this
    exact (AbsoluteValue.nonpos_iff _).mp this
  let c : Fˣ := Units.mk0 (u i₁)⁻¹ (inv_ne_zero hc0)
  let z : GeneralLinear n F := (GeneralLinear.scalarToCenter (n := n) c : GeneralLinear n F)
  have hz : z ∈ Subgroup.center (GeneralLinear n F) := (GeneralLinear.scalarToCenter (n := n) c).2
  refine ⟨z, hz, ?_⟩
  set g' := g * z with hg'_def
  have hzx : x * z = z * x := Subgroup.mem_center_iff.mp hz x
  have hconj : g' * x * g'⁻¹ = y := by
    calc g' * x * g'⁻¹ = g * (z * x) * z⁻¹ * g⁻¹ := by rw [hg'_def]; group
      _ = g * (x * z) * z⁻¹ * g⁻¹ := by rw [hzx]
      _ = y := by rw [hy_def]; group
  set w : Fin n → F := (g' : Matrix (Fin n) (Fin n) F) *ᵥ v₀ with hw_def
  have hwu : w = (u i₁)⁻¹ • u := by
    rw [hw_def, hu_def, hg'_def, Units.val_mul, ← mulVec_mulVec, ← mulVec_smul]
    congr 1
    have hz_val : (z : Matrix (Fin n) (Fin n) F) = Matrix.scalar (Fin n) (u i₁)⁻¹ := rfl
    ext k
    rw [hz_val, Matrix.scalar_apply, Matrix.mulVec_diagonal]
    rfl
  have hwS : w ∈ Sv := by
    rw [hwu]
    refine ⟨fun j => ?_, Set.mem_iUnion.mpr ⟨i₁, ?_⟩⟩
    · simp only [Pi.smul_apply, smul_eq_mul, AbsoluteValue.map_mul, map_inv₀]
      rw [inv_mul_le_iff₀ (AbsoluteValue.pos _ hc0), mul_one]
      exact hi₁ j
    · simp only [Set.mem_ofPred_eq, Pi.smul_apply, smul_eq_mul, inv_mul_cancel₀ hc0, map_one]
  have hK : cyclicBasisMatrix (y : Matrix (Fin n) (Fin n) F) w =
      (g' : Matrix (Fin n) (Fin n) F) * cyclicBasisMatrix (x : Matrix (Fin n) (Fin n) F) v₀ := by
    rw [← hconj, hw_def]
    exact cyclicBasisMatrix_conj g' x v₀
  set A := cyclicBasisMatrix (x : Matrix (Fin n) (Fin n) F) v₀
  set Bm := cyclicBasisMatrix (y : Matrix (Fin n) (Fin n) F) w
  have hA : IsUnit A.det := (Matrix.isUnit_iff_isUnit_det _).mp
    (isUnit_cyclicBasisMatrix_of_irreducible (hCe x hx) hv₀)
  have hBm : IsUnit Bm.det := (Matrix.isUnit_iff_isUnit_det _).mp
    (isUnit_cyclicBasisMatrix_of_irreducible (hDirr y hyD) (hSv0 w hwS))
  have hg' : (g' : Matrix (Fin n) (Fin n) F) = Bm * A⁻¹ := by
    rw [hK, Matrix.mul_nonsing_inv_cancel_right _ _ hA]
  have hg'inv : ((g'⁻¹ : GeneralLinear n F) : Matrix (Fin n) (Fin n) F) = A * Bm⁻¹ := by
    have h1 : ((g'⁻¹ : GeneralLinear n F) : Matrix (Fin n) (Fin n) F) * Bm = A := by
      rw [hK, ← mul_assoc, Units.inv_mul, one_mul]
    rw [← h1, Matrix.mul_nonsing_inv_cancel_right _ _ hBm]
  have hA1 := hb₁ _ ⟨x, hx, rfl⟩
  have hB2 := hb₂ _ ⟨(y, w), ⟨hyD, hwS⟩, rfl⟩
  have h0₁ : (0 : ℝ) ≤ B₁ := zero_le_one.trans hB₁
  have h0₂ : (0 : ℝ) ≤ B₂ := zero_le_one.trans hB₂
  intro i j
  refine ⟨?_, ?_⟩
  · rw [hg', mul_comm B₁ B₂]
    exact abs_mul_apply_le h0₂ h0₁ (fun k l => (hB2 k l).1) (fun k l => (hA1 k l).2) i j
  · rw [hg'inv]
    exact abs_mul_apply_le h0₁ h0₂ (fun k l => (hA1 k l).1) (fun k l => (hB2 k l).2) i j

end Conjugation

end Langlands.BaseChange
