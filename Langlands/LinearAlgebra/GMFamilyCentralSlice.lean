import Langlands.LinearAlgebra.GMFamilyGramCoordinates

/-! # Slices of fixed central parameter

Lapid 2011, §8, p.328 integrates the main terms over pairs `(λ, λ')` with the same central
parameter. For fixed `λ`, the parameter `λ'` runs over an affine slice, which a linear change of
variables carries onto `i(𝔞_M^G)^*`. This file contains the linear algebra and measure theory of
this change of variables.

* `gramVolume_sumElim_of_orthogonal`: Gram volumes of orthogonal families multiply.
* `gramVolume_neg`: `gram(-v) = gram(v)`.
* `integral_sub_linearMap`: for an injective linear map `L : ℝʳ → U` onto a subspace of
  dimension `r` and `ν = c · du`, `∫ g(y₀ - L u) dν(u) = c · gram(L e_i)⁻¹ ∫_U g`.
* `gramVolume_mul_eq_of_map`: if `N : ℝʳ × ℝᵐ ≃ ℝⁿ` carries `ν × dz` (with `ν = c · du`) to
  `δ · dx`, `Ψ : ℝⁿ ≃ a`, `Ψ N(·, 0)` takes values in a subspace `U ⊆ a` of dimension `r`, and
  the vectors `Ψ N(0, e_k)` are in duality with a family `z` of `a ⊓ Uᗮ`, then
  `c · gram(Ψ e_k) · gram(z) = δ · gram(Ψ N(e_i, 0))`. -/

noncomputable section

open scoped RealInnerProductSpace
open MeasureTheory

namespace Langlands.GMFamily

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- The Gram volume of two mutually orthogonal families is the product of their Gram volumes. -/
theorem gramVolume_sumElim_of_orthogonal {ι κ : Type*} [Fintype ι] [Fintype κ]
    (u : ι → V) (w : κ → V) (h : ∀ i j, ⟪u i, w j⟫ = 0) :
    gramVolume (Sum.elim u w) = gramVolume u * gramVolume w := by
  classical
  have hgram : Matrix.gram ℝ (Sum.elim u w) =
      Matrix.fromBlocks (Matrix.gram ℝ u) 0 0 (Matrix.gram ℝ w) := by
    ext (i | i) (j | j)
    · simp [Matrix.gram_apply]
    · simp [Matrix.gram_apply, h]
    · simp [Matrix.gram_apply, real_inner_comm, h]
    · simp [Matrix.gram_apply]
  rw [gramVolume_eq_sqrt_det, gramVolume_eq_sqrt_det, gramVolume_eq_sqrt_det, hgram,
    Matrix.det_fromBlocks_zero₂₁, Real.sqrt_mul (Matrix.posSemidef_gram ℝ u).det_nonneg]

/-- Negating a family does not change its Gram volume. -/
theorem gramVolume_neg {ι : Type*} [Fintype ι] (v : ι → V) :
    gramVolume (fun i => -v i) = gramVolume v := by
  simp only [gramVolume, inner_neg_neg]

variable [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]

/-- **Integration over a slice.** For an injective linear map `L : ℝʳ → U` onto a subspace of
dimension `r`, `y₀ ∈ U` and `ν = c · du`,
`∫ g(y₀ - L u) dν(u) = c · gram(L e_i)⁻¹ ∫_U g`. -/
theorem integral_sub_linearMap {r : ℕ} (U : Submodule ℝ V) (L : (Fin r → ℝ) →ₗ[ℝ] U)
    (hL : Function.Injective L) (hr : Module.finrank ℝ U = r) {c : ℝ} (hc : 0 ≤ c) (y₀ : U)
    (g : U → ℂ) :
    ∫ u, g (y₀ - L u) ∂(ENNReal.ofReal c • (volume : Measure (Fin r → ℝ))) =
      ((c * (gramVolume fun i => (L (Pi.single i 1) : V))⁻¹ : ℝ) : ℂ) * ∫ y, g y := by
  have hbij : Function.Bijective L := by
    refine ⟨hL, ?_⟩
    rw [← LinearMap.injective_iff_surjective_of_finrank_eq_finrank (by simp [hr])]
    exact hL
  let Φ : (Fin r → ℝ) ≃ₗ[ℝ] U := (LinearEquiv.ofBijective L hbij).trans (LinearEquiv.neg ℝ)
  have hΦ (u : Fin r → ℝ) : Φ u = -L u := rfl
  have h1 := integral_add_linearEquiv Φ y₀ g
  simp only [hΦ, ← sub_eq_add_neg] at h1
  rw [integral_smul_measure, h1, ENNReal.toReal_ofReal hc, Complex.real_smul, ← mul_assoc,
    Complex.ofReal_mul]
  congr 3
  have h2 : gramVolume (fun i => (-L (Pi.single i 1) : U)) =
      gramVolume (fun i => (L (Pi.single i 1) : U)) := gramVolume_neg _
  rw [h2]
  rfl

/-- **The constant of a central slice.** Let `N : ℝʳ × ℝᵐ ≃ ℝⁿ` carry `ν × dz` to `δ · dx`,
where `ν = c · du`, and let `Ψ : ℝⁿ ≃ a`. Suppose that `Ψ N(u, 0)` lies in a subspace
`U ≤ a` of dimension `r`, and that the vectors `Ψ N(0, e_k)` are in duality with a family `z` of
`a ⊓ Uᗮ`. Then `c · gram(Ψ e_k) · gram(z) = δ · gram(Ψ N(e_i, 0))`. -/
theorem gramVolume_mul_eq_of_map {n r m : ℕ} (a U : Submodule ℝ V) (hUa : U ≤ a)
    (hU : Module.finrank ℝ U = r) (Ψ : (Fin n → ℝ) ≃ₗ[ℝ] a)
    (N : ((Fin r → ℝ) × (Fin m → ℝ)) ≃ₗ[ℝ] (Fin n → ℝ)) {ν : Measure (Fin r → ℝ)} {c δ : ℝ}
    (hc : 0 < c) (hν : ν = ENNReal.ofReal c • volume) (hδ : 0 < δ)
    (hN : Measure.map N (ν.prod (volume : Measure (Fin m → ℝ))) =
      ENNReal.ofReal δ • (volume : Measure (Fin n → ℝ)))
    (hL : ∀ u, (Ψ (N (u, 0)) : V) ∈ U) (z : Fin m → V) (hz : ∀ s, z s ∈ Uᗮ ⊓ a)
    (hdual : ∀ k s, ⟪(Ψ (N (0, Pi.single k 1)) : V), z s⟫ = if k = s then 1 else 0) :
    c * gramVolume (fun k => (Ψ (Pi.single k 1) : V)) * gramVolume z =
      δ * gramVolume (fun i => (Ψ (N (Pi.single i 1, 0)) : V)) := by
  classical
  -- the isomorphism `M = Ψ ∘ N ∘ (ℝ^{r ⊕ m} ≃ ℝʳ × ℝᵐ)`
  let S : (Fin r ⊕ Fin m → ℝ) ≃ₗ[ℝ] (Fin r → ℝ) × (Fin m → ℝ) :=
    LinearEquiv.sumArrowLequivProdArrow (Fin r) (Fin m) ℝ ℝ
  let M : (Fin r ⊕ Fin m → ℝ) ≃ₗ[ℝ] a := (S.trans N).trans Ψ
  have hMinl (i : Fin r) : M (Pi.single (Sum.inl i) 1) = Ψ (N (Pi.single i 1, 0)) := by
    change Ψ (N (S _)) = _
    congr 2
    ext j <;> simp [S, LinearEquiv.sumArrowLequivProdArrow, Pi.single_apply]
  have hMinr (k : Fin m) : M (Pi.single (Sum.inr k) 1) = Ψ (N (0, Pi.single k 1)) := by
    change Ψ (N (S _)) = _
    congr 2
    ext j <;> simp [S, LinearEquiv.sumArrowLequivProdArrow, Pi.single_apply]
  -- dimensions
  have hfa : Module.finrank ℝ a = n := by
    rw [← LinearEquiv.finrank_eq Ψ, Module.finrank_fin_fun]
  have hn : r + m = n := by
    have := LinearEquiv.finrank_eq N
    simp only [Module.finrank_prod, Module.finrank_fin_fun] at this
    exact this
  have hZ : Module.finrank ℝ (Uᗮ ⊓ a : Submodule ℝ V) = m :=
    Submodule.finrank_add_inf_finrank_orthogonal' hUa (by rw [hU, hfa, hn])
  -- the measure computation: `gram(M e) = c · gram(Ψ e) / δ`
  have hmeasN : Measurable (N : (Fin r → ℝ) × (Fin m → ℝ) → (Fin n → ℝ)) :=
    (LinearMap.continuous_of_finiteDimensional N.toLinearMap).measurable
  have hmeasS : Measurable (S : (Fin r ⊕ Fin m → ℝ) → (Fin r → ℝ) × (Fin m → ℝ)) :=
    (LinearMap.continuous_of_finiteDimensional S.toLinearMap).measurable
  have hmeasΨ : Measurable (Ψ : (Fin n → ℝ) → a) :=
    (LinearMap.continuous_of_finiteDimensional Ψ.toLinearMap).measurable
  have hS : Measure.map S (volume : Measure (Fin r ⊕ Fin m → ℝ)) =
      (volume : Measure (Fin r → ℝ)).prod (volume : Measure (Fin m → ℝ)) :=
    (measurePreserving_sumPiEquivProdPi (fun _ : Fin r ⊕ Fin m => (volume : Measure ℝ))).map_eq
  have hpos : ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (Φ : (ι → ℝ) ≃ₗ[ℝ] a),
      0 < gramVolume (fun i => Φ (Pi.single i 1)) := by
    intro ι _ _ Φ
    let b : Module.Basis ι ℝ a := (Pi.basisFun ℝ ι).map Φ
    have hbi (i : ι) : b i = Φ (Pi.single i 1) := by simp [b]
    have := (gramVolume_pos_iff (fun i => b i)).mpr b.linearIndependent
    simpa only [hbi] using this
  have hM := map_volume_linearEquiv M
  have hΨ := map_volume_linearEquiv Ψ
  have hchain : Measure.map M (volume : Measure (Fin r ⊕ Fin m → ℝ)) =
      (ENNReal.ofReal c)⁻¹ • (ENNReal.ofReal δ •
        (ENNReal.ofReal (gramVolume (fun k => Ψ (Pi.single k 1))))⁻¹ • (volume : Measure a)) := by
    have hcomp : (M : (Fin r ⊕ Fin m → ℝ) → a) = Ψ ∘ N ∘ S := rfl
    have hprod : (volume : Measure (Fin r → ℝ)).prod (volume : Measure (Fin m → ℝ)) =
        (ENNReal.ofReal c)⁻¹ • ν.prod (volume : Measure (Fin m → ℝ)) := by
      rw [hν, Measure.prod_smul_left, smul_smul,
        ENNReal.inv_mul_cancel (by simpa using hc) ENNReal.ofReal_ne_top, one_smul]
    rw [hcomp, ← Measure.map_map hmeasΨ (hmeasN.comp hmeasS),
      ← Measure.map_map hmeasN hmeasS, hS, hprod, Measure.map_smul, hN, Measure.map_smul,
      Measure.map_smul, hΨ, ENNReal.ofReal_inv_of_pos (hpos Ψ)]
    all_goals first | exact hmeasΨ.aemeasurable | exact hmeasN.aemeasurable
  rw [hM, ENNReal.ofReal_inv_of_pos (hpos M)] at hchain
  -- compare the scalars on the unit ball
  have hball0 : (volume : Measure a) (Metric.ball 0 1) ≠ 0 :=
    (Metric.measure_ball_pos _ _ one_pos).ne'
  have hballtop : (volume : Measure a) (Metric.ball 0 1) ≠ ⊤ := measure_ball_lt_top.ne
  have hscal := congrArg (fun μ : Measure a => μ (Metric.ball 0 1)) hchain
  simp only [Measure.smul_apply, smul_eq_mul] at hscal
  rw [← mul_assoc, ← mul_assoc] at hscal
  have hscal' := (ENNReal.mul_left_inj hball0 hballtop).1 hscal
  have hreal := congrArg ENNReal.toReal hscal'
  rw [ENNReal.toReal_inv, ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_inv,
    ENNReal.toReal_inv, ENNReal.toReal_ofReal (hpos M).le, ENNReal.toReal_ofReal hc.le,
    ENNReal.toReal_ofReal hδ.le, ENNReal.toReal_ofReal (hpos Ψ).le] at hreal
  -- `gram(M e) = gram(L e) · gram(K - pr_U K)` and `gram(K - pr_U K) · gram(z) = 1`
  let u : Fin r → V := fun i => (Ψ (N (Pi.single i 1, 0)) : V)
  let K : Fin m → V := fun k => (Ψ (N (0, Pi.single k 1)) : V)
  have hMe : (fun b => (M (Pi.single b 1) : V)) = Sum.elim u K := by
    funext b
    rcases b with i | k
    · simp only [Sum.elim_inl, u, hMinl]
    · simp only [Sum.elim_inr, K, hMinr]
  have hli : LinearIndependent ℝ u := by
    let f : (Fin r → ℝ) →ₗ[ℝ] V :=
      a.subtype ∘ₗ Ψ.toLinearMap ∘ₗ N.toLinearMap ∘ₗ LinearMap.inl ℝ _ _
    have hf : Function.Injective f := by
      intro x y hxy
      have h1 : Ψ (N (x, 0)) = Ψ (N (y, 0)) := Subtype.ext hxy
      have h2 := N.injective (Ψ.injective h1)
      exact (Prod.mk.injEq _ _ _ _ ▸ h2).1
    have := (Pi.basisFun ℝ (Fin r)).linearIndependent.map' f (LinearMap.ker_eq_bot.mpr hf)
    convert this using 1
    funext i
    simp [u, f]
  have hschur := gramVolume_sumElim_sub_starProjection U u (fun i => hL _) hli
    (by rw [Fintype.card_fin, hU]) K
  let w : Fin m → V := fun k => K k - U.starProjection (K k)
  have hw (k : Fin m) : w k ∈ Uᗮ ⊓ a := by
    refine ⟨Submodule.sub_starProjection_mem_orthogonal (K k), ?_⟩
    exact a.sub_mem (Ψ _).2 (hUa (Submodule.starProjection_apply_mem U (K k)))
  have hwz (k s : Fin m) : ⟪w k, z s⟫ = if k = s then 1 else 0 := by
    have hzU : z s ∈ Uᗮ := (hz s).1
    have h0 : ⟪U.starProjection (K k), z s⟫ = 0 :=
      Submodule.inner_right_of_mem_orthogonal (Submodule.starProjection_apply_mem U (K k)) hzU
    simp only [w, inner_sub_left, h0, sub_zero]
    exact hdual k s
  have hdualgram := gramVolume_mul_gramVolume_of_inner_eq (Uᗮ ⊓ a) w z hw hz
    (by rw [Fintype.card_fin, hZ]) hwz
  have hMgram : gramVolume (fun b => (M (Pi.single b 1) : a)) = gramVolume u * gramVolume w := by
    change gramVolume (fun b => (M (Pi.single b 1) : V)) = _
    rw [hMe]
    exact hschur
  have hΨgram : gramVolume (fun k => Ψ (Pi.single k 1)) =
      gramVolume (fun k => (Ψ (Pi.single k 1) : V)) := rfl
  rw [hMgram] at hreal
  have hzpos : gramVolume z ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at hdualgram
    exact zero_ne_one hdualgram
  have hwpos : gramVolume w ≠ 0 := by
    intro h0
    rw [h0, zero_mul] at hdualgram
    exact zero_ne_one hdualgram
  have hupos : gramVolume u ≠ 0 := by
    intro h0
    have := hpos M
    change 0 < gramVolume (fun b => (M (Pi.single b 1) : V)) at this
    rw [hMe, hschur, h0, zero_mul] at this
    exact lt_irrefl 0 this
  have hΨpos := (hpos Ψ).ne'
  change c * gramVolume (fun k => Ψ (Pi.single k 1)) * gramVolume z = δ * gramVolume u
  field_simp at hreal
  have hw' : gramVolume w = (gramVolume z)⁻¹ := eq_inv_of_mul_eq_one_left hdualgram
  rw [hw'] at hreal
  field_simp at hreal
  linarith [hreal]

end Langlands.GMFamily
