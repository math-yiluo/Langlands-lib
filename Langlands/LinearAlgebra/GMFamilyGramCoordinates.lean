import Langlands.LinearAlgebra.GMFamilyAffineBases
import Langlands.LinearAlgebra.GMFamilyRelativeFourier

/-! # Gram volumes and Lebesgue measure in linear coordinates

Linear algebra and measure theory used to compare the normalizations of the main term of Lapid's
formula (2) with those of Lemma 8.

* `gramVolume_transform`: a square change of a family multiplies its Gram volume by the absolute
  value of the determinant.
* `gramVolume_sumElim_sub_starProjection`: the Gram volume of a basis `u` of a subspace `U`
  followed by vectors `w_j` is that of `u` times that of the components `w_j - pr_U w_j`.
* `gramVolume_mul_gramVolume_of_inner_eq`: two families of a subspace in duality have Gram
  volumes with product `1`.
* `volume_parallelepiped_inner`: the parallelepiped of the coordinate vectors
  `(⟪p_k, w_j⟫)_k ∈ ℝⁿ` has volume `gram(p) · gram(w)`.
* `map_volume_linearEquiv`, `integral_add_linearEquiv`: Lebesgue measure on `ℝ^ι` carried to a
  Euclidean space by a linear isomorphism `Φ` is `gram(Φ(e_i))⁻¹` times the Euclidean volume.
* `exists_eq_smul_volume_of_measurePreserving`: if a linear isomorphism carries `ν × dz` to
  Lebesgue measure then `ν` is a positive multiple of Lebesgue measure. -/

noncomputable section

open scoped RealInnerProductSpace
open MeasureTheory

namespace Langlands.GMFamily

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

section Transform

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

omit [DecidableEq ι] in
/-- The Gram matrix of the family `w_j = ∑_i N_{ij} v_i` is `Nᵀ G N`. -/
theorem gram_transform (v : ι → V) (N : Matrix ι ι ℝ) :
    Matrix.gram ℝ (fun j => ∑ i, N i j • v i) =
      N.transpose * Matrix.gram ℝ v * N := by
  ext j k
  simp only [Matrix.gram_apply, Matrix.mul_apply, Matrix.transpose_apply, sum_inner, inner_sum,
    real_inner_smul_left, real_inner_smul_right, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun l _ => ?_
  ring

/-- The Gram volume as the square root of the determinant of the Gram matrix, for any decidable
equality on the index type. -/
theorem gramVolume_eq_sqrt_det (v : ι → V) :
    gramVolume v = Real.sqrt (Matrix.gram ℝ v).det := by
  unfold gramVolume
  congr

/-- `gramVolume_eq_abs_det_toMatrix` for any decidable equality on the index type. -/
theorem gramVolume_eq_abs_det_toMatrix' (o : OrthonormalBasis ι ℝ V) (v : ι → V) :
    gramVolume v = |(o.toBasis.toMatrix v).det| := by
  rw [gramVolume_eq_abs_det_toMatrix o v]
  congr

/-- **Change of family.** `gram(∑_i N_{ij} v_i) = |det N| · gram(v)`. -/
theorem gramVolume_transform (v : ι → V) (N : Matrix ι ι ℝ) :
    gramVolume (fun j => ∑ i, N i j • v i) = |N.det| * gramVolume v := by
  rw [gramVolume_eq_sqrt_det, gramVolume_eq_sqrt_det, gram_transform, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose,
    show N.det * (Matrix.gram ℝ v).det * N.det = N.det ^ 2 * (Matrix.gram ℝ v).det by ring,
    Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq_eq_abs]

end Transform

section Orthogonal

variable [FiniteDimensional ℝ V] {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- **Gram volume of a basis followed by further vectors.** If `u` is a basis of the subspace
`U` (independent, with `|ι| = dim U`), then
`gram(u, w) = gram(u) · gram(w - pr_U w)`. -/
theorem gramVolume_sumElim_sub_starProjection (U : Submodule ℝ V) (u : ι → V)
    (hu : ∀ i, u i ∈ U) (hli : LinearIndependent ℝ u)
    (hcard : Fintype.card ι = Module.finrank ℝ U) (w : κ → V) :
    gramVolume (Sum.elim u w) =
      gramVolume u * gramVolume (fun j => w j - U.starProjection (w j)) := by
  classical
  let u' : ι → U := fun i => ⟨u i, hu i⟩
  have hli' : LinearIndependent ℝ u' :=
    LinearIndependent.of_comp U.subtype (by simpa [u', Function.comp_def] using hli)
  let b : Module.Basis ι ℝ U := basisOfLinearIndependentOfCardEqFinrank' u' hli' hcard
  have hb (i : ι) : (b i : V) = u i := by
    simp [b, u']
  let X : Matrix ι κ ℝ := Matrix.of fun i j => b.repr (U.orthogonalProjectionOnto (w j)) i
  have hproj (j : κ) : U.starProjection (w j) = ∑ i, X i j • u i := by
    have h := b.sum_repr (U.orthogonalProjectionOnto (w j))
    have h' := congrArg (fun y : U => (y : V)) h
    simp only [Submodule.coe_sum, Submodule.coe_smul, hb] at h'
    rw [Submodule.starProjection_apply, ← h']
    simp [X]
  let w' : κ → V := fun j => w j - U.starProjection (w j)
  let N : Matrix (ι ⊕ κ) (ι ⊕ κ) ℝ := Matrix.fromBlocks 1 (-X) 0 1
  have hN : N.det = 1 := by
    simp [N]
  have hfam : Sum.elim u w' = fun k => ∑ l, N l k • Sum.elim u w l := by
    funext k
    rcases k with i | j
    · simp [N, Matrix.fromBlocks, Matrix.one_apply, Fintype.sum_sum_type]
    · simp only [Sum.elim_inr, Fintype.sum_sum_type, Sum.elim_inl, w', hproj]
      simp [N, Matrix.fromBlocks, Matrix.one_apply, sub_eq_add_neg, add_comm]
  have h1 : gramVolume (Sum.elim u w') = gramVolume (Sum.elim u w) := by
    rw [hfam, gramVolume_transform, hN, abs_one, one_mul]
  have horth (i : ι) (j : κ) : ⟪u i, w' j⟫ = 0 := by
    rw [real_inner_comm]
    exact U.starProjection_inner_eq_zero (w j) (u i) (hu i)
  have hgram : Matrix.gram ℝ (Sum.elim u w') =
      Matrix.fromBlocks (Matrix.gram ℝ u) 0 0 (Matrix.gram ℝ w') := by
    ext k l
    rcases k with i | j <;> rcases l with i' | j'
    · rfl
    · simp [Matrix.gram_apply, horth]
    · simp [Matrix.gram_apply, real_inner_comm, horth]
    · rfl
  rw [← h1]
  change gramVolume (Sum.elim u w') = gramVolume u * gramVolume w'
  rw [gramVolume_eq_sqrt_det, gramVolume_eq_sqrt_det, gramVolume_eq_sqrt_det, hgram,
    Matrix.det_fromBlocks_zero₂₁, Real.sqrt_mul (Matrix.posSemidef_gram ℝ u).det_nonneg]

/-- **Families in duality.** If `z` and `c` are families of a subspace `Z` with `|κ| = dim Z`
and `⟪z_r, c_s⟫ = δ_{rs}`, then `gram(z) · gram(c) = 1`. -/
theorem gramVolume_mul_gramVolume_of_inner_eq (Z : Submodule ℝ V) (z c : κ → V)
    (hz : ∀ r, z r ∈ Z) (hc : ∀ r, c r ∈ Z) (hcard : Fintype.card κ = Module.finrank ℝ Z)
    [DecidableEq κ] (hd : ∀ r s, ⟪z r, c s⟫ = if r = s then 1 else 0) :
    gramVolume z * gramVolume c = 1 := by
  let z' : κ → Z := fun r => ⟨z r, hz r⟩
  let c' : κ → Z := fun r => ⟨c r, hc r⟩
  let o : OrthonormalBasis κ ℝ Z := (stdOrthonormalBasis ℝ Z).reindex
    (Fintype.equivOfCardEq (by rw [Fintype.card_fin, hcard]))
  have hz' : gramVolume z = gramVolume z' := gramVolume_subtype Z z'
  have hc' : gramVolume c = gramVolume c' := gramVolume_subtype Z c'
  rw [hz', hc', gramVolume_eq_abs_det_toMatrix' o, gramVolume_eq_abs_det_toMatrix' o, ← abs_mul,
    ← Matrix.det_transpose (o.toBasis.toMatrix z'), ← Matrix.det_mul]
  have hP : (o.toBasis.toMatrix z').transpose * o.toBasis.toMatrix c' = 1 := by
    ext r s
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Module.Basis.toMatrix_apply,
      OrthonormalBasis.coe_toBasis_repr_apply, OrthonormalBasis.repr_apply_apply]
    rw [show (∑ l, ⟪o l, z' r⟫ * ⟪o l, c' s⟫) = ∑ l, ⟪z' r, o l⟫ * ⟪o l, c' s⟫ by
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [real_inner_comm]]
    rw [o.sum_inner_mul_inner (z' r) (c' s)]
    change ⟪z r, c s⟫ = _
    rw [hd, Matrix.one_apply]
  rw [hP, Matrix.det_one, abs_one]

/-- **Parallelepipeds of inner-product coordinates.** For families `p : Fin n → V` and
`w : κ → V` with `|κ| = n = dim V`, the parallelepiped in `ℝⁿ` spanned by the coordinate vectors
`(⟪p_k, w_j⟫)_k` has Lebesgue measure `gram(p) · gram(w)`. -/
theorem volume_parallelepiped_inner {n : ℕ} (p : Fin n → V) (w : κ → V)
    (hκ : Fintype.card κ = n) (hV : Module.finrank ℝ V = n) :
    volume (parallelepiped (fun j : κ => fun k : Fin n => ⟪p k, w j⟫)) =
      ENNReal.ofReal (gramVolume p * gramVolume w) := by
  classical
  let σ : κ ≃ Fin n := Fintype.equivOfCardEq (by rw [hκ, Fintype.card_fin])
  let b : Module.Basis κ ℝ (Fin n → ℝ) := (Pi.basisFun ℝ (Fin n)).reindex σ.symm
  have hb : b.addHaar = volume := by
    rw [Module.Basis.addHaar_reindex, volume_pi_eq_basisFun_addHaar]
  let o : OrthonormalBasis κ ℝ V := (stdOrthonormalBasis ℝ V).reindex
    (Fintype.equivOfCardEq (by rw [Fintype.card_fin, hκ, hV]))
  rw [← hb, MeasureTheory.Measure.addHaar_parallelepiped, Module.Basis.det_apply]
  have hM : b.toMatrix (fun j : κ => fun k : Fin n => ⟪p k, w j⟫) =
      (o.toBasis.toMatrix (p ∘ σ)).transpose * o.toBasis.toMatrix w := by
    ext i j
    simp only [Module.Basis.toMatrix_apply, Matrix.mul_apply, Matrix.transpose_apply,
      OrthonormalBasis.coe_toBasis_repr_apply, OrthonormalBasis.repr_apply_apply, b,
      Module.Basis.repr_reindex_apply, Pi.basisFun_repr, Equiv.symm_symm, Function.comp_apply]
    rw [show (∑ l, ⟪o l, p (σ i)⟫ * ⟪o l, w j⟫) = ∑ l, ⟪p (σ i), o l⟫ * ⟪o l, w j⟫ by
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [real_inner_comm]]
    rw [o.sum_inner_mul_inner]
  rw [hM, Matrix.det_mul, Matrix.det_transpose, abs_mul, ← gramVolume_eq_abs_det_toMatrix' o,
    ← gramVolume_eq_abs_det_toMatrix' o, gramVolume_reindex]

end Orthogonal

section Measures

variable [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] {ι : Type*} [Fintype ι]
  [DecidableEq ι]

/-- **Lebesgue measure carried by a linear isomorphism.** For `Φ : ℝ^ι ≃ V`,
`Φ_*(dX) = gram(Φ(e_i))⁻¹ · dV`. -/
theorem map_volume_linearEquiv (Φ : (ι → ℝ) ≃ₗ[ℝ] V) :
    Measure.map Φ (volume : Measure (ι → ℝ)) =
      ENNReal.ofReal (gramVolume (fun i => Φ (Pi.single i 1)))⁻¹ • (volume : Measure V) := by
  classical
  let b : Module.Basis ι ℝ V := (Pi.basisFun ℝ ι).map Φ
  have hbi (i : ι) : b i = Φ (Pi.single i 1) := by
    simp [b]
  have hmap : Measure.map Φ (volume : Measure (ι → ℝ)) = b.addHaar := by
    rw [← volume_pi_eq_basisFun_addHaar]
    exact Module.Basis.map_addHaar (Pi.basisFun ℝ ι) Φ.toContinuousLinearEquiv
  let o : OrthonormalBasis ι ℝ V := (stdOrthonormalBasis ℝ V).reindex
    (Fintype.equivOfCardEq (by simp [Module.finrank_eq_card_basis b]))
  have hpos : 0 < gramVolume (fun i => b i) := (gramVolume_pos_iff _).mpr b.linearIndependent
  have hpar : (volume : Measure V) (parallelepiped b) =
      ENNReal.ofReal (gramVolume fun i => b i) := by
    rw [← o.addHaar_eq_volume, Measure.addHaar_parallelepiped, gramVolume_eq_abs_det o]
    congr
    exact Subsingleton.elim _ _
  have hvol : (volume : Measure V) = ENNReal.ofReal (gramVolume fun i => b i) • b.addHaar := by
    have h := Measure.addHaarMeasure_unique (volume : Measure V) b.parallelepiped
    rw [Module.Basis.coe_parallelepiped, hpar] at h
    rw [Module.Basis.addHaar_def]
    exact h
  have hgv : gramVolume (fun i => Φ (Pi.single i 1)) = gramVolume (fun i => b i) := by
    simp only [hbi]
  rw [hmap, hgv, hvol, smul_smul, ENNReal.ofReal_inv_of_pos hpos,
    ENNReal.inv_mul_cancel (by simpa using hpos) ENNReal.ofReal_ne_top, one_smul]

/-- **Integration in affine coordinates.** For `Φ : ℝ^ι ≃ V`, `y₀ ∈ V` and `g : V → ℂ`,
`∫ g(y₀ + Φ X) dX = gram(Φ(e_i))⁻¹ ∫_V g`. -/
theorem integral_add_linearEquiv (Φ : (ι → ℝ) ≃ₗ[ℝ] V) (y₀ : V) (g : V → ℂ) :
    ∫ X : ι → ℝ, g (y₀ + Φ X) =
      ((gramVolume (fun i => Φ (Pi.single i 1)))⁻¹ : ℝ) * ∫ y, g y := by
  classical
  have hpos : 0 < gramVolume (fun i => Φ (Pi.single i 1)) := by
    let b : Module.Basis ι ℝ V := (Pi.basisFun ℝ ι).map Φ
    have hbi (i : ι) : b i = Φ (Pi.single i 1) := by simp [b]
    simpa [hbi] using (gramVolume_pos_iff (fun i => b i)).mpr b.linearIndependent
  have hemb : MeasurableEmbedding (Φ : (ι → ℝ) → V) :=
    (Φ.toContinuousLinearEquiv.toHomeomorph).measurableEmbedding
  have h1 : ∫ X : ι → ℝ, g (y₀ + Φ X) = ∫ y, g (y₀ + y) ∂(Measure.map Φ volume) :=
    (hemb.integral_map (fun y => g (y₀ + y))).symm
  rw [h1, map_volume_linearEquiv, integral_smul_measure, integral_add_left_eq_self,
    ENNReal.toReal_ofReal (inv_nonneg.mpr hpos.le), Complex.real_smul]

end Measures

section ProductMeasures

/-- **A factor of a measure-preserving product parametrization.** If a linear isomorphism
`A : ℝ^α × ℝ^β ≃ ℝ^γ` carries `ν × dz` to Lebesgue measure, then `ν = c · dX` for some `c > 0`. -/
theorem exists_eq_smul_volume_of_measurePreserving {α β γ : Type*} [Fintype α] [Fintype β]
    [Fintype γ] {ν : Measure (α → ℝ)}
    (A : ((α → ℝ) × (β → ℝ)) ≃ₗ[ℝ] (γ → ℝ))
    (hA : MeasurePreserving A (ν.prod (volume : Measure (β → ℝ))) volume) :
    ∃ c : ℝ, 0 < c ∧ ν = ENNReal.ofReal c • (volume : Measure (α → ℝ)) := by
  classical
  let A' : ((α → ℝ) × (β → ℝ)) ≃L[ℝ] (γ → ℝ) := A.toContinuousLinearEquiv
  have hmeas : Measurable (A'.symm : (γ → ℝ) → (α → ℝ) × (β → ℝ)) := A'.symm.continuous.measurable
  have hprod : ν.prod (volume : Measure (β → ℝ)) = Measure.map A'.symm volume := by
    have h := hA.map_eq
    rw [← h, Measure.map_map hmeas hA.measurable]
    have hid : (A'.symm : (γ → ℝ) → (α → ℝ) × (β → ℝ)) ∘ A = id := by
      funext x
      exact A'.symm_apply_apply x
    rw [hid, Measure.map_id]
  have : (Measure.map A'.symm (volume : Measure (γ → ℝ))).IsAddHaarMeasure :=
    A'.symm.isAddHaarMeasure_map volume
  have : (volume : Measure ((α → ℝ) × (β → ℝ))).IsAddHaarMeasure := by
    rw [Measure.volume_eq_prod]
    infer_instance
  obtain ⟨c, hc0, hctop, hc⟩ : ∃ c : ENNReal, c ≠ 0 ∧ c ≠ ⊤ ∧
      Measure.map A'.symm (volume : Measure (γ → ℝ)) =
        c • (volume : Measure ((α → ℝ) × (β → ℝ))) := by
    refine ⟨(Measure.addHaarScalarFactor (Measure.map A'.symm (volume : Measure (γ → ℝ)))
      (volume : Measure ((α → ℝ) × (β → ℝ))) : ENNReal), ?_, ENNReal.coe_ne_top, ?_⟩
    · exact ENNReal.coe_ne_zero.mpr (Measure.addHaarScalarFactor_pos_of_isAddHaarMeasure _ _).ne'
    · exact Measure.isAddLeftInvariant_eq_smul _ _
  refine ⟨c.toReal, ENNReal.toReal_pos hc0 hctop, ?_⟩
  rw [ENNReal.ofReal_toReal hctop]
  ext s hs
  have hbox : (volume : Measure (β → ℝ)) (Set.univ.pi fun _ => Set.Icc (0 : ℝ) 1) = 1 := by
    simp [Real.volume_Icc_pi]
  have h1 := congrArg (fun μ : Measure ((α → ℝ) × (β → ℝ)) =>
    μ (s ×ˢ (Set.univ.pi fun _ => Set.Icc (0 : ℝ) 1))) (hprod.trans hc)
  simp only [Measure.prod_prod, hbox, mul_one, Measure.smul_apply, smul_eq_mul] at h1
  rw [Measure.volume_eq_prod, Measure.prod_prod, hbox, mul_one] at h1
  rw [Measure.smul_apply, smul_eq_mul, h1]

end ProductMeasures

end Langlands.GMFamily
