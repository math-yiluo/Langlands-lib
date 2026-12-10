import Langlands.Representation.RealReductive.CartanRootCharacterDuality
import Mathlib.Algebra.Lie.Sl2

/-! # Multiplicity of the roots of a θ-stable Cartan subalgebra -/

noncomputable section

open scoped TensorProduct

set_option autoImplicit false

universe u v

namespace Langlands.RealReductive.RealReductiveGroup

attribute [local instance 100] LieRing.ofAssociativeRing

variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A] {G : Type v} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] (R : RealReductiveGroup A G)
  {h : LieSubalgebra ℝ R.lieAlgebra}

/-- Apply a real linear functional to the scalar factor of the complexified Lie algebra. -/
def complexLieAlgebraCoefficient (f : ℂ →ₗ[ℝ] ℝ) : R.complexLieAlgebra →ₗ[ℝ] R.lieAlgebra :=
  (TensorProduct.lid ℝ R.lieAlgebra).toLinearMap.comp (TensorProduct.map f LinearMap.id)

@[simp]
theorem complexLieAlgebraCoefficient_tmul (f : ℂ →ₗ[ℝ] ℝ) (z : ℂ) (X : R.lieAlgebra) :
    R.complexLieAlgebraCoefficient f (z ⊗ₜ[ℝ] X) = f z • X := by
  simp [complexLieAlgebraCoefficient]

private theorem complex_smul_lie (z : ℂ) (X Y : R.complexLieAlgebra) :
    ⁅z • X, Y⁆ = z • ⁅X, Y⁆ :=
  smul_lie (R := ℂ) z X Y

private theorem complex_lie_smul (z : ℂ) (X Y : R.complexLieAlgebra) :
    ⁅X, z • Y⁆ = z • ⁅X, Y⁆ :=
  lie_smul (R := ℂ) z X Y

/-- A vector in the zero root space is the sum of a real and an imaginary Cartan vector. -/
theorem exists_cartan_parts_of_mem_zeroRootSpace (hh : R.IsCartanSubalgebra h)
    {Z : R.complexLieAlgebra} (hZ : Z ∈ R.cartanRootSpace h 0) :
    ∃ U V : h, Z = (1 : ℂ) ⊗ₜ[ℝ] (U : R.lieAlgebra) +
      Complex.I ⊗ₜ[ℝ] (V : R.lieAlgebra) := by
  obtain ⟨U, V, hUV⟩ := R.exists_eq_one_tmul_add_I_tmul Z
  have hcomm (Y : h) : ⁅(Y : R.lieAlgebra), U⁆ = 0 ∧ ⁅(Y : R.lieAlgebra), V⁆ = 0 := by
    have he := (mem_cartanRootSpace (R := R) (𝔥 := h)).mp hZ Y
    let Yc : R.complexLieAlgebra := (1 : ℂ) ⊗ₜ[ℝ] (Y : R.lieAlgebra)
    rw [hUV, lie_add Yc, LieAlgebra.ExtendScalars.bracket_tmul,
      LieAlgebra.ExtendScalars.bracket_tmul, one_mul, one_mul,
      LinearMap.zero_apply, zero_smul] at he
    constructor
    · simpa using congrArg (R.complexLieAlgebraCoefficient Complex.reLm) he
    · simpa using congrArg (R.complexLieAlgebraCoefficient Complex.imLm) he
  have hmem {X : R.lieAlgebra} (hX : ∀ Y : h, ⁅(Y : R.lieAlgebra), X⁆ = 0) :
      X ∈ h := by
    rw [← hh.self_normalizing]
    apply (h.mem_normalizer_iff X).mpr
    intro Y hY
    rw [← lie_skew, hX ⟨Y, hY⟩, neg_zero]
    exact h.zero_mem
  exact ⟨⟨U, hmem fun Y => (hcomm Y).1⟩, ⟨V, hmem fun Y => (hcomm Y).2⟩, hUV⟩

private theorem complexDagger_involutive : Function.Involutive R.complexDagger := by
  intro X
  induction X using TensorProduct.inductionOn with
  | tmul z X => simp only [complexDagger_tmul, Complex.conj_conj,
      daggerLie_daggerLie]
  | add X Y hX hY => simp only [map_add, hX, hY]

private theorem complexTraceForm_lie_left_complex (D X Z : R.complexLieAlgebra) :
    R.complexTraceForm ⁅D, X⁆ Z = -R.complexTraceForm X ⁅D, Z⁆ := by
  obtain ⟨U, V, rfl⟩ := R.exists_eq_one_tmul_add_I_tmul D
  have hI (Y : R.lieAlgebra) :
      Complex.I ⊗ₜ[ℝ] Y = Complex.I • ((1 : ℂ) ⊗ₜ[ℝ] Y) := by
    rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
  rw [hI, add_lie, add_lie, R.complex_smul_lie, R.complex_smul_lie, map_add, LinearMap.add_apply,
    map_smul, LinearMap.smul_apply, map_add, map_smul, R.complexTraceForm_lie_left,
    R.complexTraceForm_lie_left, smul_neg, neg_add]

/-- The complex trace form is invariant under the complex Lie bracket. -/
theorem complexTraceForm_lie_cyclic (X Y Z : R.complexLieAlgebra) :
    R.complexTraceForm ⁅X, Y⁆ Z = R.complexTraceForm X ⁅Y, Z⁆ := by
  rw [← lie_skew, map_neg, LinearMap.neg_apply, R.complexTraceForm_lie_left_complex, neg_neg]

/-- Bracketing vectors in two Cartan root spaces adds their weights. -/
theorem lie_mem_cartanRootSpace_add {α β : h →ₗ[ℝ] ℂ}
    {X Z : R.complexLieAlgebra} (hX : X ∈ R.cartanRootSpace h α)
    (hZ : Z ∈ R.cartanRootSpace h β) : ⁅X, Z⁆ ∈ R.cartanRootSpace h (α + β) := by
  rw [mem_cartanRootSpace] at hX hZ ⊢
  intro Y
  rw [leibniz_lie, hX, hZ, R.complex_smul_lie, R.complex_lie_smul,
    LinearMap.add_apply, add_smul]

private theorem lie_eq_zero_of_pairing_eq_zero (hh : R.IsCartanSubalgebra h)
    (hd : ∀ Y ∈ h, R.daggerLie Y ∈ h)
    {α : h →ₗ[ℝ] ℂ} {X Z : R.complexLieAlgebra} (hX : X ∈ R.cartanRootSpace h α)
    (hZ : Z ∈ R.cartanRootSpace h (-α)) (hXZ : R.complexTraceForm X Z = 0) :
    ⁅X, Z⁆ = 0 := by
  have hcentral : ⁅X, Z⁆ ∈ R.cartanRootSpace h 0 := by
    simpa only [add_neg_cancel] using R.lie_mem_cartanRootSpace_add hX hZ
  have hD : R.complexDagger ⁅X, Z⁆ ∈ R.cartanRootSpace h 0 := by
    have he : R.daggerConjRoot hd (0 : h →ₗ[ℝ] ℂ) = 0 := by ext; simp [daggerConjRoot]
    simpa only [he] using complexDagger_mem_cartanRootSpace hd hcentral
  obtain ⟨U, V, hUV⟩ := R.exists_cartan_parts_of_mem_zeroRootSpace hh hD
  have horth (Y : h) :
      R.complexTraceForm ⁅X, Z⁆ ((1 : ℂ) ⊗ₜ[ℝ] (Y : R.lieAlgebra)) = 0 := by
    rw [← R.complexTraceForm_comm, ← R.complexTraceForm_lie_cyclic,
      (mem_cartanRootSpace (R := R) (𝔥 := h)).mp hX Y, map_smul, LinearMap.smul_apply,
      hXZ, smul_zero]
  by_contra hn
  apply R.complexTraceForm_complexDagger_ne_zero hn
  rw [hUV, map_add, show Complex.I ⊗ₜ[ℝ] (V : R.lieAlgebra) =
    Complex.I • ((1 : ℂ) ⊗ₜ[ℝ] (V : R.lieAlgebra)) by
      rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one], map_smul,
    horth U, horth V, smul_zero, add_zero]

/-- Every root space of a θ-stable Cartan subalgebra is one-dimensional over `ℂ`. -/
theorem finrank_cartanRootSpace_eq_one (hh : R.IsThetaStableCartan h)
    {α : h →ₗ[ℝ] ℂ} (hα : R.IsCartanRoot h α) :
    Module.finrank ℂ (R.cartanRootSpace h α) = 1 := by
  have hd (Y : R.lieAlgebra) (hY : Y ∈ h) : R.daggerLie Y ∈ h := by
    have hθ : R.lieCartan Y ∈ h.toSubmodule.map R.lieCartan := ⟨Y, hY, rfl⟩
    rw [hh.2] at hθ
    exact h.toSubmodule.neg_mem_iff.mp hθ
  obtain ⟨X, hX, hX0⟩ := (R.cartanRootSpace h α).ne_bot_iff.mp hα.2
  let Z := R.complexDagger X
  obtain ⟨hZ, hXZ⟩ := complexDagger_mem_neg_and_ne_zero hd hX hX0
  let H := ⁅X, Z⁆
  have hH : H ∈ R.cartanRootSpace h 0 := by
    simpa only [add_neg_cancel] using R.lie_mem_cartanRootSpace_add hX hZ
  have hH0 : H ≠ 0 := by
    intro h0
    apply hα.1
    ext Y
    have he : R.complexTraceForm ((1 : ℂ) ⊗ₜ[ℝ] (Y : R.lieAlgebra)) H =
        α Y • R.complexTraceForm X Z := by
      rw [← R.complexTraceForm_lie_cyclic, (mem_cartanRootSpace (R := R) (𝔥 := h)).mp hX Y,
        map_smul, LinearMap.smul_apply]
    have hz := he.symm
    rw [h0, map_zero, smul_eq_mul, mul_eq_zero] at hz
    exact (hz.resolve_right hXZ).trans (LinearMap.zero_apply _).symm
  have hDH : R.complexDagger H = H := by
    change R.complexDagger ⁅X, R.complexDagger X⁆ = H
    rw [R.complexDagger_lie, R.complexDagger_involutive X]
  obtain ⟨U, V, hUV⟩ := R.exists_cartan_parts_of_mem_zeroRootSpace hh.1 hH
  let a := α U + Complex.I * α V
  have hweight {β : h →ₗ[ℝ] ℂ} {W : R.complexLieAlgebra} (hW : W ∈ R.cartanRootSpace h β) :
      ⁅H, W⁆ = (β U + Complex.I * β V) • W := by
    rw [hUV, show Complex.I ⊗ₜ[ℝ] (V : R.lieAlgebra) =
      Complex.I • ((1 : ℂ) ⊗ₜ[ℝ] (V : R.lieAlgebra)) by
        rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one], add_lie, R.complex_smul_lie,
      (mem_cartanRootSpace (R := R) (𝔥 := h)).mp hW U,
      (mem_cartanRootSpace (R := R) (𝔥 := h)).mp hW V, smul_smul, add_smul]
  have ha : a ≠ 0 := by
    intro ha0
    apply R.complexTraceForm_complexDagger_ne_zero hH0
    have he : R.complexTraceForm H H = R.complexTraceForm ⁅H, X⁆ Z :=
      (R.complexTraceForm_lie_cyclic H X Z).symm
    rw [hDH, he, hweight hX]
    change R.complexTraceForm (a • X) Z = 0
    rw [ha0, zero_smul, map_zero, LinearMap.zero_apply]
  let c : ℂ := 2 / a
  have hca : c * a = 2 := div_mul_cancel₀ _ ha
  have hc : c ≠ 0 := div_ne_zero (by norm_num) ha
  have ht : IsSl2Triple (c • H) X (c • Z) := by
    refine ⟨smul_ne_zero hc hH0, R.complex_lie_smul c X Z, ?_, ?_⟩
    · rw [R.complex_smul_lie, hweight hX, smul_smul, hca, two_smul, two_nsmul]
    · have hneg : ⁅H, Z⁆ = (-a) • Z := by
        rw [hweight hZ, LinearMap.neg_apply, LinearMap.neg_apply, mul_neg, ← neg_add]
      rw [R.complex_lie_smul, R.complex_smul_lie, hneg, smul_smul c (-a),
        mul_neg, hca, neg_smul, smul_neg, two_smul, two_nsmul, smul_add]
  have hzero {W : R.complexLieAlgebra} (hW : W ∈ R.cartanRootSpace h α)
      (hWZ : R.complexTraceForm W Z = 0) : W = 0 := by
    by_contra hW0
    have hPrim : ht.symm.HasPrimitiveVectorWith W (-2 : ℂ) := by
      refine ⟨hW0, ?_, ?_⟩
      · rw [neg_lie, R.complex_smul_lie, hweight hW, smul_smul, hca, neg_smul]
      · rw [R.complex_smul_lie, ← lie_skew, R.lie_eq_zero_of_pairing_eq_zero hh.1 hd hW hZ hWZ,
          neg_zero, smul_zero]
    obtain ⟨n, hn⟩ := hPrim.exists_nat
    have hN := congrArg Complex.re hn
    norm_num at hN
    linarith [show 0 ≤ (n : ℝ) from Nat.cast_nonneg n]
  rw [finrank_eq_one_iff']
  refine ⟨⟨X, hX⟩, fun h0 => hX0 (congrArg Subtype.val h0), ?_⟩
  intro Y
  let b := R.complexTraceForm (Y : R.complexLieAlgebra) Z / R.complexTraceForm X Z
  have hY (Y : R.cartanRootSpace h α) : (Y : R.complexLieAlgebra) ∈ R.cartanRootSpace h α := Y.2
  have hpair : R.complexTraceForm ((Y : R.complexLieAlgebra) - b • X) Z = 0 := by
    rw [map_sub, LinearMap.sub_apply, map_smul, LinearMap.smul_apply, smul_eq_mul,
      div_mul_cancel₀ _ hXZ, sub_self]
  exact ⟨b, Subtype.ext (sub_eq_zero.mp
    (hzero ((R.cartanRootSpace h α).sub_mem (hY Y) ((R.cartanRootSpace h α).smul_mem b hX))
      hpair)).symm⟩

end Langlands.RealReductive.RealReductiveGroup
