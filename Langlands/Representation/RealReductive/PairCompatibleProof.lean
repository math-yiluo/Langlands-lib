import Langlands.Representation.RealReductive.PairCompatible

/-!
# Compatibility of the Harish-Chandra pair

The adjoint action of the Cartan fixed subgroup restricts to its tangent vectors and
has differential given by the Lie bracket. Together with the real form and tangent
span computations, this proves `HarishChandraPairCompatibleStatement` (Knapp–Vogan
1995, (1.64)–(1.65), and Wallach 1988, §§2.1.1, 2.1.4–2.1.5).
-/

noncomputable section

open scoped TensorProduct

set_option autoImplicit false

namespace Langlands.RealReductive

attribute [local instance 100] LieRing.ofAssociativeRing

universe u v

namespace RealReductiveGroup

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
  [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  (R : RealReductiveGroup 𝔸 G)

/-- Along a curve in the Cartan fixed subgroup through `1`, the ambient tangent
vector is skew for `†`, and the inverse curve has the negative tangent vector. -/
private theorem tangent_skew_and_hasDerivAt_inv (γ : ℝ → R.maximalCompact)
    (Y : R.lieAlgebra) (hγ : γ 0 = 1)
    (hY : HasDerivAt (fun t => (R.toUnits (γ t : G) : 𝔸)) (Y : 𝔸) 0) :
    Y ∈ R.realKAlgebra ∧
      HasDerivAt (fun t => (((R.toUnits (γ t : G))⁻¹ : 𝔸ˣ) : 𝔸)) (-(Y : 𝔸)) 0 := by
  let := moduleNormedRing 𝔸
  let := moduleNormedAlgebra 𝔸
  let g : ℝ → 𝔸ˣ := fun t => R.toUnits (γ t : G)
  change HasDerivAt (fun t => (g t : 𝔸)) (Y : 𝔸) 0 at hY
  have hg : g 0 = 1 := by simp [g, hγ]
  have hInvEq : (fun t => R.dagger (g t : 𝔸)) = fun t => ((g t)⁻¹ : 𝔸ˣ).val := by
    funext t
    have ht := (R.mem_maximalCompact_iff_cartanUnits (γ t)).mp (γ t).2
    simpa only [cartanUnits_apply, inv_inv, Langlands.Shimura.AlgebraInvolution.units_val] using
      congrArg (fun w : 𝔸ˣ => (w⁻¹ : 𝔸ˣ).val) ht
  have hInv : HasDerivAt (fun t => ((g t)⁻¹ : 𝔸ˣ).val) (R.dagger (Y : 𝔸)) 0 := by
    rw [← hInvEq]
    exact R.dagger.linear.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt 0 hY
  have hprod := hInv.fun_mul hY
  simp only [Units.inv_mul, hg, inv_one, Units.val_one, mul_one, one_mul] at hprod
  have hskew : R.dagger (Y : 𝔸) = -(Y : 𝔸) :=
    eq_neg_of_add_eq_zero_left (hprod.unique (hasDerivAt_const (0 : ℝ) (1 : 𝔸)))
  exact ⟨R.mem_realKAlgebra.mpr hskew, hskew ▸ hInv⟩

/-- Inverting a tangent curve in the maximal compact negates its tangent vector. -/
theorem isPairTangent_inv {γ : ℝ → R.maximalCompact} {X : R.complexLieAlgebra}
    (h : R.IsPairTangent γ X) : R.IsPairTangent (fun t => (γ t)⁻¹) (-X) := by
  obtain ⟨hγ, Y, rfl, hY⟩ := h
  refine ⟨by simp [hγ], -Y, by rw [TensorProduct.tmul_neg], ?_⟩
  change HasDerivAt (fun t => (R.toUnits ((γ t : G)⁻¹) : 𝔸)) (-(Y : 𝔸)) 0
  simpa only [map_inv] using (R.tangent_skew_and_hasDerivAt_inv γ Y hγ hY).2

/-- The derivative of real conjugation by a curve in `K` through `1` is the
commutator with its tangent vector, computed in the ambient algebra. -/
private theorem hasDerivAt_maximalCompactAdjoint (γ : ℝ → R.maximalCompact)
    (Y : R.lieAlgebra) (hγ : γ 0 = 1)
    (hY : HasDerivAt (fun t => (R.toUnits (γ t : G) : 𝔸)) (Y : 𝔸) 0) (Z : R.lieAlgebra) :
    HasDerivAt (fun t => (R.maximalCompactAdjoint (γ t) Z : 𝔸)) (↑⁅Y, Z⁆ : 𝔸) 0 := by
  let := moduleNormedRing 𝔸
  let := moduleNormedAlgebra 𝔸
  have hinv := (R.tangent_skew_and_hasDerivAt_inv γ Y hγ hY).2
  simpa only [coe_maximalCompactAdjoint, LieSubalgebra.coe_bracket,
    LieRing.of_associative_ring_bracket, hγ, Subgroup.coe_one, map_one, inv_one, Units.val_one,
    one_mul, mul_one, mul_neg, sub_eq_add_neg] using (hY.mul_const (Z : 𝔸)).fun_mul hinv

/-- After testing with a complex-linear functional, the differential of the
complexified adjoint action along a tangent curve is the Lie bracket. -/
private theorem hasDerivAt_pairAdjoint (γ : ℝ → R.maximalCompact) (Y : R.lieAlgebra)
    (hγ : γ 0 = 1) (hY : HasDerivAt (fun t => (R.toUnits (γ t : G) : 𝔸)) (Y : 𝔸) 0)
    (y : R.complexLieAlgebra) (ℓ : R.complexLieAlgebra →ₗ[ℂ] ℂ) :
    HasDerivAt (fun t => ℓ (R.pairAdjoint (γ t) y)) (ℓ ⁅(1 : ℂ) ⊗ₜ[ℝ] Y, y⁆) 0 := by
  induction y using TensorProduct.inductionOn with
  | tmul z Z =>
      let := moduleNormedRing 𝔸
      let := moduleNormedAlgebra 𝔸
      let f := (ℓ.restrictScalars ℝ).comp (TensorProduct.mk ℝ ℂ R.lieAlgebra z)
      obtain ⟨F, hF⟩ := f.exists_extend (p := R.lieAlgebra.toSubmodule)
      have hF_apply (T : R.lieAlgebra) : F (T : 𝔸) = ℓ (z ⊗ₜ[ℝ] T) :=
        LinearMap.congr_fun hF T
      have hd := R.hasDerivAt_maximalCompactAdjoint γ Y hγ hY Z
      have hdF := F.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt 0 hd
      change HasDerivAt (fun t => F (R.maximalCompactAdjoint (γ t) Z : 𝔸))
        (F (↑⁅Y, Z⁆ : 𝔸)) 0 at hdF
      simpa only [hF_apply, pairAdjoint_tmul, LieAlgebra.ExtendScalars.bracket_tmul, one_mul]
        using hdF
  | add y z hy hz =>
      simpa only [map_add, LieRing.lie_add] using hy.fun_add hz

/-- The pair of a linear real reductive group satisfies all the compatibility
conditions for its real form, compact tangent vectors and adjoint action. -/
theorem harishChandraPair_isCompatible : R.harishChandraPair.IsCompatible := by
  refine
    { zero_mem_realForm := ⟨0, TensorProduct.tmul_zero _ _⟩
      add_mem_realForm := ?_
      smul_mem_realForm := ?_
      lie_mem_realForm := ?_
      span_realForm := ?_
      eq_zero_of_I_smul_mem_realForm := ?_
      ad_mem_realForm := ?_
      tangent_zero := fun _ _ h => h.1
      tangent_mem_kAlgebra := ?_
      tangent_mem_realForm := ?_
      kAlgebra_le_span_tangent := ?_
      tangent_conj := ?_
      hasDerivAt_ad := ?_ }
  · rintro _ ⟨X, rfl⟩ _ ⟨Y, rfl⟩
    exact ⟨X + Y, TensorProduct.tmul_add _ _ _⟩
  · rintro r _ ⟨X, rfl⟩
    refine ⟨r • X, ?_⟩
    change (1 : ℂ) ⊗ₜ[ℝ] (r • X) = (r : ℂ) • ((1 : ℂ) ⊗ₜ[ℝ] X)
    simp only [TensorProduct.tmul_smul, TensorProduct.smul_tmul', Complex.real_smul, smul_eq_mul]
  · rintro _ ⟨X, rfl⟩ _ ⟨Y, rfl⟩
    exact ⟨⁅X, Y⁆, by rw [LieAlgebra.ExtendScalars.bracket_tmul, one_mul]⟩
  · apply Submodule.eq_top_iff'.mpr
    intro x
    induction x using TensorProduct.inductionOn with
    | tmul z X =>
        rw [TensorProduct.tmul_eq_smul_one_tmul]
        exact Submodule.smul_mem _ z (Submodule.subset_span ⟨X, rfl⟩)
    | add x y hx hy => exact Submodule.add_mem _ hx hy
  · rintro _ ⟨X, rfl⟩ ⟨Y, hY⟩
    have he := congrArg (fun t : R.complexLieAlgebra =>
      TensorProduct.lid ℝ R.lieAlgebra (TensorProduct.map Complex.imLm LinearMap.id t)) hY
    have hX : X = 0 := by
      simpa [TensorProduct.smul_tmul', smul_eq_mul, Complex.imLm_coe] using he.symm
    simp [hX]
  · rintro k _ ⟨X, rfl⟩
    exact ⟨R.maximalCompactAdjoint k X, (R.pairAdjoint_tmul k 1 X).symm⟩
  · rintro γ _ ⟨hγ, Y, rfl, hY⟩
    have hskew := (R.tangent_skew_and_hasDerivAt_inv γ Y hγ hY).1
    change (1 : ℂ) ⊗ₜ[ℝ] Y ∈ R.kAlgebra.toSubmodule
    rw [kAlgebra_toSubmodule]
    exact Submodule.tmul_mem_baseChange_of_mem _ hskew
  · rintro _ _ ⟨_, Y, rfl, _⟩
    exact ⟨Y, rfl⟩
  · intro x hx
    change x ∈ R.kAlgebra.toSubmodule at hx
    rw [kAlgebra_toSubmodule_eq_span] at hx
    refine Submodule.span_mono ?_ hx
    rintro _ ⟨Y, hY, rfl⟩
    exact ⟨R.maximalCompactOneParameter hY, R.isPairTangent_maximalCompactOneParameter hY⟩
  · rintro γ _ ⟨hγ, Y, rfl, hY⟩ k
    refine ⟨by simp [hγ], R.maximalCompactAdjoint k Y, R.pairAdjoint_tmul k 1 Y, ?_⟩
    let := moduleNormedRing 𝔸
    let := moduleNormedAlgebra 𝔸
    rw [coe_maximalCompactAdjoint]
    simpa only [Subgroup.coe_mul, Subgroup.coe_inv, map_mul, map_inv, Units.val_mul] using
      (hY.const_mul (R.toUnits (k : G) : 𝔸)).mul_const (((R.toUnits (k : G))⁻¹ : 𝔸ˣ) : 𝔸)
  · rintro γ _ ⟨hγ, Y, rfl, hY⟩ y ℓ
    exact R.hasDerivAt_pairAdjoint γ Y hγ hY y ℓ

end RealReductiveGroup

/-- The compatibility statement holds for every linear real reductive group. -/
theorem harishChandraPairCompatible : HarishChandraPairCompatibleStatement.{u, v} := by
  intro 𝔸 _ _ _ _ _ G _ _ _ R
  exact R.harishChandraPair_isCompatible

end Langlands.RealReductive
