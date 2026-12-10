import Langlands.Representation.RealReductive.CartanRootCharacterDuality
import Mathlib.Algebra.Lie.Sl2

/-! # Multiplicity and reducedness of the roots of a θ-stable Cartan subalgebra -/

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

private theorem daggerLie_mem_cartan_of_isThetaStable (hh : R.IsThetaStableCartan h)
    {Y : R.lieAlgebra} (hY : Y ∈ h) : R.daggerLie Y ∈ h := by
  have hθ : R.lieCartan Y ∈ h.toSubmodule.map R.lieCartan := ⟨Y, hY, rfl⟩
  rw [hh.2] at hθ
  exact h.toSubmodule.neg_mem_iff.mp hθ

private theorem lie_cartanCombination_of_mem_cartanRootSpace (U V : h)
    {β : h →ₗ[ℝ] ℂ} {W : R.complexLieAlgebra} (hW : W ∈ R.cartanRootSpace h β) :
    ⁅(1 : ℂ) ⊗ₜ[ℝ] (U : R.lieAlgebra) + Complex.I ⊗ₜ[ℝ] (V : R.lieAlgebra), W⁆ =
      (β U + Complex.I * β V) • W := by
  rw [show Complex.I ⊗ₜ[ℝ] (V : R.lieAlgebra) =
    Complex.I • ((1 : ℂ) ⊗ₜ[ℝ] (V : R.lieAlgebra)) by
      rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one], add_lie, R.complex_smul_lie,
    (R.mem_cartanRootSpace h).mp hW U, (R.mem_cartanRootSpace h).mp hW V,
    smul_smul, add_smul]

private theorem exists_isSl2Triple_of_mem_cartanRootSpace (hh : R.IsThetaStableCartan h)
    {α : h →ₗ[ℝ] ℂ} (hα : α ≠ 0) {X : R.complexLieAlgebra}
    (hX : X ∈ R.cartanRootSpace h α) (hX0 : X ≠ 0) :
    ∃ (c : ℂ) (U V : h),
      R.complexDagger X ∈ R.cartanRootSpace h (-α) ∧
      R.complexTraceForm X (R.complexDagger X) ≠ 0 ∧ c * (α U + Complex.I * α V) = 2 ∧
      IsSl2Triple (c • ((1 : ℂ) ⊗ₜ[ℝ] (U : R.lieAlgebra) + Complex.I ⊗ₜ[ℝ] (V : R.lieAlgebra)))
        X (c • R.complexDagger X) := by
  let Z := R.complexDagger X
  obtain ⟨hZ, hXZ⟩ := R.complexDagger_mem_neg_and_ne_zero
    (fun _ hY => R.daggerLie_mem_cartan_of_isThetaStable hh hY) hX hX0
  let H := ⁅X, Z⁆
  have hH : H ∈ R.cartanRootSpace h 0 := by
    simpa only [add_neg_cancel] using R.lie_mem_cartanRootSpace_add hX hZ
  have hH0 : H ≠ 0 := by
    intro h0
    apply hα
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
    rw [hUV, R.lie_cartanCombination_of_mem_cartanRootSpace U V hW]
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
  exact ⟨c, U, V, hZ, hXZ, hca, hUV ▸ ht⟩

/-- Every root space of a θ-stable Cartan subalgebra is one-dimensional over `ℂ`. -/
theorem finrank_cartanRootSpace_eq_one (hh : R.IsThetaStableCartan h)
    {α : h →ₗ[ℝ] ℂ} (hα : R.IsCartanRoot h α) :
    Module.finrank ℂ (R.cartanRootSpace h α) = 1 := by
  obtain ⟨X, hX, hX0⟩ := (R.cartanRootSpace h α).ne_bot_iff.mp hα.2
  let Z := R.complexDagger X
  obtain ⟨c, U, V, hZ, hXZ, hca, ht⟩ := R.exists_isSl2Triple_of_mem_cartanRootSpace hh hα.1 hX hX0
  let H := (1 : ℂ) ⊗ₜ[ℝ] (U : R.lieAlgebra) + Complex.I ⊗ₜ[ℝ] (V : R.lieAlgebra)
  have hweight {W : R.complexLieAlgebra} (hW : W ∈ R.cartanRootSpace h α) :
      ⁅H, W⁆ = (α U + Complex.I * α V) • W :=
    R.lie_cartanCombination_of_mem_cartanRootSpace U V hW
  have hzero {W : R.complexLieAlgebra} (hW : W ∈ R.cartanRootSpace h α)
      (hWZ : R.complexTraceForm W Z = 0) : W = 0 := by
    by_contra hW0
    have hPrim : ht.symm.HasPrimitiveVectorWith W (-2 : ℂ) := by
      refine ⟨hW0, ?_, ?_⟩
      · rw [neg_lie, R.complex_smul_lie, hweight hW, smul_smul, hca, neg_smul]
      · rw [R.complex_smul_lie, ← lie_skew, R.lie_eq_zero_of_pairing_eq_zero hh.1
          (fun _ hY => R.daggerLie_mem_cartan_of_isThetaStable hh hY) hW hZ hWZ, neg_zero, smul_zero]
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

private theorem isCartanRoot_neg (hh : R.IsThetaStableCartan h)
    {α : h →ₗ[ℝ] ℂ} (hα : R.IsCartanRoot h α) : R.IsCartanRoot h (-α) := by
  obtain ⟨X, hX, hX0⟩ := (R.cartanRootSpace h α).ne_bot_iff.mp hα.2
  obtain ⟨hZ, hXZ⟩ := R.complexDagger_mem_neg_and_ne_zero
    (fun _ hY => R.daggerLie_mem_cartan_of_isThetaStable hh hY) hX hX0
  refine ⟨neg_ne_zero.mpr hα.1, (R.cartanRootSpace h (-α)).ne_bot_iff.mpr ⟨_, hZ, ?_⟩⟩
  intro h0
  apply hXZ
  rw [h0, map_zero]

private theorem not_isCartanRoot_two_smul (hh : R.IsThetaStableCartan h)
    {α : h →ₗ[ℝ] ℂ} (hα : R.IsCartanRoot h α) : ¬ R.IsCartanRoot h ((2 : ℝ) • α) := by
  intro h2α
  obtain ⟨X, hX, hX0⟩ := (R.cartanRootSpace h α).ne_bot_iff.mp hα.2
  obtain ⟨T, hT, hT0⟩ := (R.cartanRootSpace h ((2 : ℝ) • α)).ne_bot_iff.mp h2α.2
  let Z := R.complexDagger X
  obtain ⟨c, U, V, hZ, hXZ, hca, ht⟩ := R.exists_isSl2Triple_of_mem_cartanRootSpace hh hα.1 hX hX0
  have hZT : ⁅Z, T⁆ ∈ R.cartanRootSpace h α := by
    simpa [two_smul, ← add_assoc] using R.lie_mem_cartanRootSpace_add hZ hT
  obtain ⟨b, hb⟩ := (finrank_eq_one_iff_of_nonzero'
    (⟨X, hX⟩ : R.cartanRootSpace h α) (fun h0 => hX0 (congrArg Subtype.val h0))).mp
      (R.finrank_cartanRootSpace_eq_one hh hα) ⟨_, hZT⟩
  have hb' : b • X = ⁅Z, T⁆ := congrArg Subtype.val hb
  have hpair : R.complexTraceForm ⁅Z, T⁆ Z = 0 := by
    rw [R.complexTraceForm_comm ⁅Z, T⁆ Z, ← R.complexTraceForm_lie_cyclic,
      lie_self, map_zero, LinearMap.zero_apply]
  have hzero : ⁅Z, T⁆ = 0 := by
    rw [← hb', map_smul, LinearMap.smul_apply, smul_eq_mul, mul_eq_zero] at hpair
    rw [← hb', hpair.resolve_right hXZ, zero_smul]
  have hw := R.lie_cartanCombination_of_mem_cartanRootSpace U V hT
  have hweight : c * (((2 : ℝ) • α) U + Complex.I * ((2 : ℝ) • α) V) = 4 := by
    simp only [LinearMap.smul_apply, Complex.real_smul, Complex.ofReal_ofNat]
    linear_combination 2 * hca
  have hp : ht.symm.HasPrimitiveVectorWith T (-4 : ℂ) := by
    refine ⟨hT0, ?_, ?_⟩
    · rw [neg_lie, R.complex_smul_lie, hw, smul_smul, hweight, neg_smul]
    · rw [R.complex_smul_lie, hzero, smul_zero]
  obtain ⟨n, hn⟩ := hp.exists_nat
  have hn' := congrArg Complex.re hn
  norm_num at hn'
  linarith [show 0 ≤ (n : ℝ) from Nat.cast_nonneg n]

private theorem exists_int_of_lie_eq_smul {H E F T : R.complexLieAlgebra} {μ : ℂ}
    (ht : IsSl2Triple H E F) (hT0 : T ≠ 0) (hT : ⁅H, T⁆ = μ • T) :
    ∃ k : ℤ, μ = (k : ℂ) := by
  let e := LieModule.toEnd ℂ R.complexLieAlgebra R.complexLieAlgebra E
  let d := LieModule.toEnd ℂ R.complexLieAlgebra R.complexLieAlgebra H
  let weight (i : ℕ) := μ + 2 * (i : ℂ)
  have hweight (i : ℕ) : ⁅H, (e ^ i) T⁆ = weight i • (e ^ i) T :=
    ht.lie_h_pow_toEnd_e hT i
  have hvanish : ∃ i : ℕ, (e ^ i) T = 0 := by
    by_contra! hne
    have hinj : Function.Injective weight := by
      intro i j hij
      simpa [weight] using hij
    have hev (w : Set.range weight) :
        d.HasEigenvector w ((e ^ w.property.choose) T) := by
      set i := w.property.choose
      have hi : weight i = (w : ℂ) := w.property.choose_spec
      refine ⟨?_, hne i⟩
      rw [Module.End.mem_eigenspace_iff, ← hi]
      exact hweight i
    exact (Set.infinite_range_of_injective hinj)
      ((d.eigenvectors_linearIndependent _ _ hev).finite)
  obtain ⟨i, hi, hi'⟩ := Nat.exists_not_and_succ_of_not_zero_of_exists hT0 hvanish
  have hp : ht.HasPrimitiveVectorWith ((e ^ i) T) (weight i) := by
    refine ⟨hi, hweight i, ?_⟩
    rwa [IsSl2Triple.lie_e_pow_toEnd_e (R := ℂ) i]
  obtain ⟨n, hn⟩ := hp.exists_nat
  refine ⟨(n : ℤ) - 2 * i, ?_⟩
  push_cast
  exact eq_sub_of_add_eq hn

private theorem exists_int_of_isCartanRoot_real_smul (hh : R.IsThetaStableCartan h)
    {α : h →ₗ[ℝ] ℂ} (hα : R.IsCartanRoot h α) (r : ℝ)
    (hrα : R.IsCartanRoot h (r • α)) : ∃ k : ℤ, 2 * r = (k : ℝ) := by
  obtain ⟨X, hX, hX0⟩ := (R.cartanRootSpace h α).ne_bot_iff.mp hα.2
  obtain ⟨T, hT, hT0⟩ := (R.cartanRootSpace h (r • α)).ne_bot_iff.mp hrα.2
  obtain ⟨c, U, V, _, _, hca, ht⟩ := R.exists_isSl2Triple_of_mem_cartanRootSpace hh hα.1 hX hX0
  have hw := R.lie_cartanCombination_of_mem_cartanRootSpace U V hT
  have hweight : c * ((r • α) U + Complex.I * (r • α) V) = 2 * (r : ℂ) := by
    simp only [LinearMap.smul_apply, Complex.real_smul]
    linear_combination (r : ℂ) * hca
  obtain ⟨k, hk⟩ := R.exists_int_of_lie_eq_smul ht hT0 (by
    rw [R.complex_smul_lie, hw, smul_smul, hweight])
  exact ⟨k, by simpa [Complex.mul_re] using congrArg Complex.re hk⟩

private theorem eq_of_isCartanRoot_pos_smul (hh : R.IsThetaStableCartan h)
    {α β : h →ₗ[ℝ] ℂ} (hα : R.IsCartanRoot h α) (hβ : R.IsCartanRoot h β)
    {r : ℝ} (hr : 0 < r) (h : β = r • α) : β = α := by
  have hback : α = r⁻¹ • β := by rw [h, smul_smul, inv_mul_cancel₀ hr.ne', one_smul]
  obtain ⟨s, hs⟩ := R.exists_int_of_isCartanRoot_real_smul hh hα r (h ▸ hβ)
  obtain ⟨t, ht⟩ := R.exists_int_of_isCartanRoot_real_smul hh hβ r⁻¹ (hback ▸ hα)
  have hst' : (s : ℝ) * (t : ℝ) = 4 := by
    rw [← hs, ← ht]
    field_simp
    ring
  have hst : s * t = 4 := by exact_mod_cast hst'
  have hdvd : s ∣ 4 := ⟨t, hst.symm⟩
  have hspos : 0 < s := by
    exact_mod_cast (show 0 < (s : ℝ) by rw [← hs]; positivity)
  have hsle : s ≤ 4 := Int.le_of_dvd (by decide) hdvd
  interval_cases s
  · have hr' : r = 2⁻¹ := by norm_num at hs ⊢; linarith
    have h2β : (2 : ℝ) • β = α := by rw [h, hr', smul_smul]; norm_num
    exact (R.not_isCartanRoot_two_smul hh hβ (h2β ▸ hα)).elim
  · have hr' : r = 1 := by norm_num at hs; linarith
    simpa [hr'] using h
  · norm_num at hdvd
  · have hr' : r = 2 := by norm_num at hs; linarith
    exact (R.not_isCartanRoot_two_smul hh hα ((h.trans (by rw [hr'])) ▸ hβ)).elim

/-- Reducedness of the Cartan roots on real lines. -/
def HasReducedCartanRoots (𝔥 : LieSubalgebra ℝ R.lieAlgebra) : Prop :=
  ∀ {α β : 𝔥 →ₗ[ℝ] ℂ} {r : ℝ}, R.IsCartanRoot 𝔥 α → R.IsCartanRoot 𝔥 β →
    β = r • α → β = α ∨ β = -α

/-- Two real-proportional roots of a θ-stable Cartan subalgebra agree up to sign. -/
theorem hasReducedCartanRoots (hh : R.IsThetaStableCartan h) : R.HasReducedCartanRoots h := by
  intro α β r hα hβ h
  rcases lt_trichotomy r 0 with hr | rfl | hr
  · have hn : β = (-r) • (-α) := by rw [h, smul_neg, neg_smul, neg_neg]
    exact Or.inr (R.eq_of_isCartanRoot_pos_smul hh (R.isCartanRoot_neg hh hα) hβ
      (neg_pos.mpr hr) hn)
  · exact (hβ.1 (h.trans (zero_smul _ _))).elim
  · exact Or.inl (R.eq_of_isCartanRoot_pos_smul hh hα hβ hr h)

end Langlands.RealReductive.RealReductiveGroup
