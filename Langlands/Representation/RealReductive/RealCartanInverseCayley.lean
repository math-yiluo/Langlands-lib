import Langlands.Algebra.ComplexifiedLieSubalgebra
import Langlands.Representation.RealReductive.RealCartanRootCayley
import Langlands.Representation.RealReductive.ThetaStableCartanRootDecomposition

/-! # The real Cartan of an inverse Cayley transform -/

set_option autoImplicit false

noncomputable section

open scoped TensorProduct

namespace Langlands.RealReductive.RealReductiveGroup

open private complexLieInclusion_lie
  from Langlands.Representation.RealReductive.InnerTypeConnectedProof

universe u v

variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A] {G : Type v} [Group G]
  [TopologicalSpace G] [IsTopologicalGroup G] (R : RealReductiveGroup A G)

private theorem expAd_neg_left (X Y : R.complexLieAlgebra) :
    expAd R.complexLieAlgebra (-X) (expAd R.complexLieAlgebra X Y) = Y := by
  apply R.complexLieToAmbient_injective
  simp only [R.complexLieToAmbient_expAd, R.complexExp_neg, inv_inv, mul_assoc,
    Units.inv_mul, mul_one, Units.inv_mul_cancel_left]

/-- The Lie automorphism obtained by conjugation by a complex hull exponential. -/
def complexExpAdjoint (X : R.complexLieAlgebra) :
    R.complexLieAlgebra ≃ₗ⁅ℂ⁆ R.complexLieAlgebra where
  __ := expAd R.complexLieAlgebra X
  map_lie' := by
    intro Y Z
    change expAd _ X ⁅Y, Z⁆ = ⁅expAd _ X Y, expAd _ X Z⁆
    apply R.complexLieToAmbient_injective
    have hl (U V : R.complexLieAlgebra) : R.complexLieToAmbient ⁅U, V⁆ =
        R.complexLieToAmbient U * R.complexLieToAmbient V -
          R.complexLieToAmbient V * R.complexLieToAmbient U := complexLieInclusion_lie R U V
    simp only [hl, R.complexLieToAmbient_expAd, mul_sub, sub_mul, mul_assoc,
      Units.inv_mul_cancel_left]
  invFun := expAd R.complexLieAlgebra (-X)
  left_inv := R.expAd_neg_left X
  right_inv Y := by
    change expAd _ X (expAd _ (-X) Y) = Y
    simpa only [neg_neg] using R.expAd_neg_left (-X) Y

@[simp] theorem complexExpAdjoint_apply (X Y : R.complexLieAlgebra) :
    R.complexExpAdjoint X Y = expAd R.complexLieAlgebra X Y := rfl

namespace RealCartanRootTriple

variable {R} {h : LieSubalgebra ℝ R.lieAlgebra} {α : h →ₗ[ℝ] ℂ}
  (P : R.RealCartanRootTriple h α)

private theorem lie_cartan_compactDirection (Z : h) :
    ⁅(Z : R.lieAlgebra), P.compactDirection⁆ =
      (α Z).re • (P.positive + R.daggerLie P.positive) := by
  rw [compactDirection, lie_sub, P.positive_bracket, P.negative_bracket,
    neg_smul, sub_neg_eq_add, smul_add]

private theorem inverseCayleyCartan_bracket (hh : R.IsCartanSubalgebra h)
    (Z W : h) (hZ : (α Z).re = 0) (hW : (α W).re = 0) (c d : ℝ) :
    ⁅(Z : R.lieAlgebra) + c • P.compactDirection,
      (W : R.lieAlgebra) + d • P.compactDirection⁆ = 0 := by
  have hz : ⁅(Z : R.lieAlgebra), P.compactDirection⁆ = 0 := by
    rw [P.lie_cartan_compactDirection, hZ, zero_smul]
  have hw : ⁅P.compactDirection, (W : R.lieAlgebra)⁆ = 0 := by
    rw [← lie_skew, P.lie_cartan_compactDirection, hW, zero_smul, neg_zero]
  simp only [add_lie, lie_add, lie_smul, smul_lie, hz, hw,
    lie_eq_zero_of_isCartanSubalgebra hh Z.property W.property, lie_self, smul_zero, add_zero]

/-- The real inverse Cayley Cartan is the sum of the root kernel and the
real compact direction `E - F`. -/
def inverseCayleyCartan (hh : R.IsCartanSubalgebra h) : LieSubalgebra ℝ R.lieAlgebra where
  carrier := {X | ∃ Z : h, (α Z).re = 0 ∧ ∃ c : ℝ, X = (Z : R.lieAlgebra) + c • P.compactDirection}
  zero_mem' := ⟨0, by simp, 0, by simp⟩
  add_mem' := by
    rintro X Y ⟨Z, hZ, c, rfl⟩ ⟨W, hW, d, rfl⟩
    refine ⟨Z + W, by simp [hZ, hW], c + d, ?_⟩
    change _ = (Z : R.lieAlgebra) + W + (c + d) • P.compactDirection
    rw [add_smul]
    abel
  smul_mem' := by
    rintro r X ⟨Z, hZ, c, rfl⟩
    refine ⟨r • Z, by simp [Complex.real_smul, hZ], r * c, ?_⟩
    change r • ((Z : R.lieAlgebra) + c • P.compactDirection) =
      r • (Z : R.lieAlgebra) + (r * c) • P.compactDirection
    rw [smul_add, smul_smul]
  lie_mem' := by
    rintro X Y ⟨Z, hZ, c, rfl⟩ ⟨W, hW, d, rfl⟩
    exact ⟨0, by simp, 0, by rw [P.inverseCayleyCartan_bracket hh Z W hZ hW]; simp⟩

theorem mem_inverseCayleyCartan (hh : R.IsCartanSubalgebra h) (X : R.lieAlgebra) :
    X ∈ P.inverseCayleyCartan hh ↔
      ∃ Z : h, (α Z).re = 0 ∧ ∃ c : ℝ, X = (Z : R.lieAlgebra) + c • P.compactDirection :=
  Iff.rfl

private theorem scalar_tmul_mem_complexification (C : LieSubalgebra ℝ R.lieAlgebra)
    (z : ℂ) {X : R.lieAlgebra} (hX : X ∈ C) : z ⊗ₜ[ℝ] X ∈ C.complexification :=
  ⟨z ⊗ₜ[ℝ] (⟨X, hX⟩ : C), rfl⟩

private theorem complexification_mapsTo_of_one_tmul (C : LieSubalgebra ℝ R.lieAlgebra)
    {T : LieSubalgebra ℂ R.complexLieAlgebra}
    (f : R.complexLieAlgebra →ₗ[ℂ] R.complexLieAlgebra)
    (hC : ∀ X : C, f ((1 : ℂ) ⊗ₜ[ℝ] (X : R.lieAlgebra)) ∈ T) :
    ∀ X ∈ C.complexification, f X ∈ T := by
  intro X hX
  obtain ⟨Y, Z, rfl⟩ := (C.mem_complexification_iff X).mp hX
  have him : Complex.I ⊗ₜ[ℝ] (Z : R.lieAlgebra) =
      Complex.I • ((1 : ℂ) ⊗ₜ[ℝ] (Z : R.lieAlgebra)) := by
    rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
  rw [him, map_add, map_smul]
  exact T.add_mem (hC Y) (T.smul_mem Complex.I (hC Z))

/-- The complexification of the real inverse Cayley Cartan is the conjugate of
the original complex Cartan by the quarter-turn. -/
theorem inverseCayleyCartan_complexification (hh : R.IsCartanSubalgebra h) :
    (P.inverseCayleyCartan hh).complexification = h.complexification.map
      (R.complexExpAdjoint ((Real.pi / 2 : ℂ) • P.rotationGenerator)).toLieHom := by
  let e := R.complexExpAdjoint ((Real.pi / 2 : ℂ) • P.rotationGenerator)
  let C := P.inverseCayleyCartan hh
  let D := h.complexification.map e.toLieHom
  have hfix (Z : h) (hZ : (α Z).re = 0) :
      e ((1 : ℂ) ⊗ₜ[ℝ] (Z : R.lieAlgebra)) = (1 : ℂ) ⊗ₜ[ℝ] (Z : R.lieAlgebra) := by
    change expAd _ _ _ = _
    rw [P.expAd_quarterTurn_apply, hZ]
    simp
  have hturn : e ((1 : ℂ) ⊗ₜ[ℝ] (P.coroot : R.lieAlgebra)) =
      (-Complex.I) ⊗ₜ[ℝ] P.compactDirection := by
    change expAd _ _ _ = _
    rw [P.expAd_quarterTurn_apply, P.coroot_value]
    norm_num
  have hj : (-Complex.I) ⊗ₜ[ℝ] P.compactDirection ∈ D :=
    ⟨_, scalar_tmul_mem_complexification h 1 P.coroot.property, hturn⟩
  have hL : (1 : ℂ) ⊗ₜ[ℝ] P.compactDirection ∈ D := by
    have he := D.smul_mem Complex.I hj
    rwa [TensorProduct.smul_tmul', smul_eq_mul, mul_neg, Complex.I_mul_I, neg_neg] at he
  have hk (Z : h) (hZ : (α Z).re = 0) : (1 : ℂ) ⊗ₜ[ℝ] (Z : R.lieAlgebra) ∈ D :=
    ⟨_, scalar_tmul_mem_complexification h 1 Z.property, hfix Z hZ⟩
  change C.complexification = D
  apply le_antisymm
  · intro X hX
    have hreal (Y : C) : (1 : ℂ) ⊗ₜ[ℝ] (Y : R.lieAlgebra) ∈ D := by
      obtain ⟨Z, hZ, r, hY⟩ := (P.mem_inverseCayleyCartan hh Y).mp Y.property
      rw [hY, TensorProduct.tmul_add, TensorProduct.tmul_smul,
        ← IsScalarTower.algebraMap_smul ℂ]
      exact D.add_mem (hk Z hZ) (D.smul_mem (algebraMap ℝ ℂ r) hL)
    simpa only [LinearMap.id_apply] using
      complexification_mapsTo_of_one_tmul C LinearMap.id
        (by simpa only [LinearMap.id_apply] using hreal) X hX
  · rintro _ ⟨X, hX, rfl⟩
    apply complexification_mapsTo_of_one_tmul h e.toLinearEquiv.toLinearMap ?_ X hX
    intro Z
    let r : ℝ := (α Z).re / 2
    let W : h := Z - r • P.coroot
    have hW : (α W).re = 0 := by
      simp only [W, map_sub, map_smul, Complex.sub_re, Complex.real_smul, Complex.mul_re,
        Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, P.coroot_value]
      dsimp only [r]
      ring
    have hWC : (W : R.lieAlgebra) ∈ C := ⟨W, hW, 0, by simp⟩
    have hLC : P.compactDirection ∈ C := ⟨0, by simp, 1, by simp⟩
    have hWc : (1 : ℂ) ⊗ₜ[ℝ] (W : R.lieAlgebra) =
        (1 : ℂ) ⊗ₜ[ℝ] (Z : R.lieAlgebra) -
          ((α Z).re / 2 : ℂ) • ((1 : ℂ) ⊗ₜ[ℝ] (P.coroot : R.lieAlgebra)) := by
      change (1 : ℂ) ⊗ₜ[ℝ] ((Z : R.lieAlgebra) - r • (P.coroot : R.lieAlgebra)) = _
      rw [TensorProduct.tmul_sub, TensorProduct.tmul_smul, ← IsScalarTower.algebraMap_smul ℂ]
      have hr : algebraMap ℝ ℂ r = ((α Z).re / 2 : ℂ) := by simp [r]
      rw [hr]
    change expAd _ _ _ ∈ C.complexification
    rw [P.expAd_quarterTurn_apply, ← hWc]
    exact C.complexification.add_mem (scalar_tmul_mem_complexification C 1 hWC)
      (C.complexification.smul_mem _ (scalar_tmul_mem_complexification C (-Complex.I) hLC))

/-- The real inverse Cayley subalgebra is a Cartan. Its complexification is
self-normalizing by conjugacy, and real coefficients descend this property. -/
theorem isCartanSubalgebra_inverseCayleyCartan (hh : R.IsCartanSubalgebra h) :
    R.IsCartanSubalgebra (P.inverseCayleyCartan hh) := by
  let C := P.inverseCayleyCartan hh
  let e := R.complexExpAdjoint ((Real.pi / 2 : ℂ) • P.rotationGenerator)
  let D := h.complexification
  have heq : C.complexification = D.map e.toLieHom := P.inverseCayleyCartan_complexification hh
  have hD : D.IsCartanSubalgebra := Langlands.Algebra.isCartanSubalgebra_complexified h hh
  have hab : IsLieAbelian C := by
    constructor
    intro X Y
    apply Subtype.ext
    obtain ⟨Z, hZ, c, hX⟩ := (P.mem_inverseCayleyCartan hh X).mp X.property
    obtain ⟨W, hW, d, hY⟩ := (P.mem_inverseCayleyCartan hh Y).mp Y.property
    change ⁅(X : R.lieAlgebra), (Y : R.lieAlgebra)⁆ = 0
    rw [hX, hY, P.inverseCayleyCartan_bracket hh Z W hZ hW]
  refine ⟨inferInstance, le_antisymm ?_ C.le_normalizer⟩
  intro X hx
  let x : R.complexLieAlgebra := (1 : ℂ) ⊗ₜ[ℝ] X
  have hxC : x ∈ C.complexification.normalizer := by
    apply (C.complexification.mem_normalizer_iff x).mpr
    intro y hy
    obtain ⟨Y, Z, rfl⟩ := (C.mem_complexification_iff _).mp hy
    have hX := (C.mem_normalizer_iff X).mp hx
    dsimp only [x]
    rw [lie_add, LieAlgebra.ExtendScalars.bracket_tmul, LieAlgebra.ExtendScalars.bracket_tmul,
      one_mul, one_mul]
    exact C.complexification.add_mem
      (scalar_tmul_mem_complexification C 1 (hX _ Y.property))
      (scalar_tmul_mem_complexification C Complex.I (hX _ Z.property))
  have hxpre : e.symm x ∈ D := by
    rw [← hD.self_normalizing]
    apply (D.mem_normalizer_iff _).mpr
    intro Y hY
    have hm : e Y ∈ C.complexification := by
      rw [heq]
      exact ⟨Y, hY, rfl⟩
    have hb := (C.complexification.mem_normalizer_iff x).mp hxC (e Y) hm
    rw [heq] at hb
    obtain ⟨Z, hZ, heZ⟩ := hb
    change e Z = ⁅x, e Y⁆ at heZ
    have he : e ⁅e.symm x, Y⁆ = e Z := by
      rw [e.map_lie, e.apply_symm_apply, heZ]
    rwa [e.injective he]
  have hXc : x ∈ C.complexification := by
    rw [heq]
    exact ⟨e.symm x, hxpre, e.apply_symm_apply x⟩
  obtain ⟨Y, Z, hYZ⟩ := (C.mem_complexification_iff x).mp hXc
  have hreal : X = (Y : R.lieAlgebra) := by
    simpa only [x, map_add, R.complexLieAlgebraCoefficient_tmul, Complex.reLm_coe,
      Complex.one_re, Complex.I_re, one_smul, zero_smul, add_zero]
      using congrArg (R.complexLieAlgebraCoefficient Complex.reLm) hYZ
  rw [hreal]
  exact Y.property

private theorem coroot_ne_zero : (P.coroot : R.lieAlgebra) ≠ 0 := by
  intro he
  have hzero : P.coroot = 0 := Subtype.ext he
  simpa [hzero] using P.coroot_value

private theorem negative_ne_zero : R.daggerLie P.positive ≠ 0 := by
  intro he
  apply P.coroot_ne_zero
  rw [← P.bracket, he, lie_zero]

include P in
private theorem daggerLie_rootKernel (hh : R.IsThetaStableCartan h) (Z : h)
    (hZ : (α Z).re = 0) :
    let W : h := ⟨R.daggerLie Z, daggerLie_mem_of_isThetaStableCartan hh _ Z.property⟩
    (α W).re = 0 := by
  let W : h := ⟨R.daggerLie Z, daggerLie_mem_of_isThetaStableCartan hh _ Z.property⟩
  have he := congrArg R.daggerLie (P.positive_bracket Z)
  rw [R.daggerLie_lie, hZ, zero_smul, map_zero] at he
  have hb : ⁅(W : R.lieAlgebra), R.daggerLie P.positive⁆ = 0 := by
    rw [← lie_skew, show (W : R.lieAlgebra) = R.daggerLie Z from rfl, he, neg_zero]
  rw [P.negative_bracket W, smul_eq_zero] at hb
  exact neg_eq_zero.mp (hb.resolve_right P.negative_ne_zero)

/-- Inverse Cayley transform at a real root preserves θ-stability. -/
theorem isThetaStableCartan_inverseCayleyCartan (hh : R.IsThetaStableCartan h) :
    R.IsThetaStableCartan (P.inverseCayleyCartan hh.1) := by
  let C := P.inverseCayleyCartan hh.1
  have hmem {X : R.lieAlgebra} (hX : X ∈ C) : R.lieCartan X ∈ C := by
    obtain ⟨Z, hZ, c, rfl⟩ := (P.mem_inverseCayleyCartan hh.1 X).mp hX
    let W : h := ⟨R.daggerLie Z, daggerLie_mem_of_isThetaStableCartan hh _ Z.property⟩
    have hW : (α W).re = 0 := P.daggerLie_rootKernel hh Z hZ
    refine (P.mem_inverseCayleyCartan hh.1 _).mpr ⟨-W, by simp [hW], c, ?_⟩
    change -R.daggerLie ((Z : R.lieAlgebra) + c • P.compactDirection) =
      -R.daggerLie Z + c • P.compactDirection
    rw [map_add, map_smul, P.daggerLie_compactDirection, smul_neg, neg_add, neg_neg]
  refine ⟨P.isCartanSubalgebra_inverseCayleyCartan hh.1, le_antisymm ?_ ?_⟩
  · rintro _ ⟨X, hX, rfl⟩
    exact hmem hX
  · intro X hX
    refine ⟨R.lieCartan X, hmem hX, ?_⟩
    change -R.daggerLie (-R.daggerLie X) = X
    rw [map_neg, R.daggerLie_daggerLie, neg_neg]

end RealCartanRootTriple
end Langlands.RealReductive.RealReductiveGroup
