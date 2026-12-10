import Langlands.Representation.RealReductive.ComplexNilradical

/-! # The action of `(M ∩ K) A` on the nilradical quotient

For a parabolic pair `P` with split component `𝔞` and nilradical `𝔫`, this file shows that the
subspace `𝔫_ℂ X` of a `(𝔤_ℂ, K)`-module `X` is stable under the elements of `K` centralizing `𝔞`
and under `𝔞`, and that these operators commute with one another. They therefore act on the
quotient `X ⧸ 𝔫_ℂ X`.
-/

noncomputable section

set_option autoImplicit false

open scoped TensorProduct

namespace Langlands.RealReductive

attribute [local instance 100] LieRing.ofAssociativeRing

universe u v w

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸]
  {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {R : RealReductiveGroup 𝔸 G}

/-- A real-linear map sending `p` into `q` sends the complex span `ℂ ⊗ p` into `ℂ ⊗ q`. -/
theorem Submodule.baseChange_apply_mem {M : Type*} [AddCommGroup M] [Module ℝ M]
    {p q : Submodule ℝ M} (f : M →ₗ[ℝ] M) (h : ∀ x ∈ p, f x ∈ q) {y : ℂ ⊗[ℝ] M}
    (hy : y ∈ p.baseChange ℂ) : f.baseChange ℂ y ∈ q.baseChange ℂ := by
  obtain ⟨a, rfl⟩ := hy
  induction a using TensorProduct.inductionOn with
  | tmul c m =>
    rw [LinearMap.baseChange_tmul, LinearMap.baseChange_tmul]
    exact Submodule.tmul_mem_baseChange_of_mem _ (h _ m.2)
  | add a b ha hb =>
    rw [map_add, map_add]
    exact add_mem ha hb

namespace ParabolicPair

variable (P : ParabolicPair R)

/-- Membership in a restricted root space: `Y ∈ 𝔤` and `H Y - Y H = α(H) Y` for `H ∈ 𝔞`. -/
theorem mem_rootSpace_iff {α : Module.Dual ℝ P.splitPart} {Y : 𝔸} :
    Y ∈ P.rootSpace α ↔
      Y ∈ R.lieAlgebra ∧ ∀ H : P.splitPart, (H : 𝔸) * Y - Y * H = α H • Y := by
  simp only [rootSpace, Submodule.mem_inf, Submodule.mem_iInf, LinearMap.mem_ker,
    LinearMap.sub_apply, LinearMap.mulLeft_apply, LinearMap.mulRight_apply,
    LinearMap.smul_apply, LinearMap.id_apply, sub_eq_zero]
  rfl

/-- A linear map of `𝔸` sending every positive root space into the nilradical sends the
nilradical into itself. -/
theorem apply_mem_nilradical_of_rootSpace (f : 𝔸 →ₗ[ℝ] 𝔸)
    (hf : ∀ α ∈ P.positiveRoots, ∀ Y ∈ P.rootSpace α, f Y ∈ P.nilradical) {Y : 𝔸}
    (hY : Y ∈ P.nilradical) : f Y ∈ P.nilradical := by
  have hle : P.nilradical ≤ P.nilradical.comap f :=
    iSup₂_le fun α hα Y hY => hf α hα Y hY
  exact hle hY

/-- An element of `K` centralizing `𝔞` preserves each restricted root space:
`H (k Y k⁻¹) - (k Y k⁻¹) H = k (H Y - Y H) k⁻¹` since `k H k⁻¹ = H`. -/
theorem ad_mem_rootSpace {k : R.maximalCompact} (hk : (k : G) ∈ P.leviSubgroup)
    {α : Module.Dual ℝ P.splitPart} {Y : 𝔸} (hY : Y ∈ P.rootSpace α) :
    R.ad k Y ∈ P.rootSpace α := by
  rw [mem_rootSpace_iff] at hY ⊢
  obtain ⟨hYg, hYH⟩ := hY
  refine ⟨?_, fun H => ?_⟩
  · have h : R.ad k Y = ((R.maximalCompactAdjoint k ⟨Y, hYg⟩ : R.lieAlgebra) : 𝔸) := by
      rw [R.ad_apply, RealReductiveGroup.coe_maximalCompactAdjoint]
    rw [h]
    exact (R.maximalCompactAdjoint k ⟨Y, hYg⟩).2
  · set u := R.toUnits k
    have hH : (u : 𝔸) * H * ((u⁻¹ : 𝔸ˣ) : 𝔸) = H := by
      rw [← R.ad_apply]
      exact (P.mem_leviSubgroup.mp hk) H H.2
    have hcomm : (u : 𝔸) * H = H * u := by
      calc (u : 𝔸) * H = (u : 𝔸) * H * ((u⁻¹ : 𝔸ˣ) : 𝔸) * u := by
            rw [mul_assoc _ ((u⁻¹ : 𝔸ˣ) : 𝔸), u.inv_mul, mul_one]
        _ = H * u := by rw [hH]
    have hcomm' : (H : 𝔸) * ((u⁻¹ : 𝔸ˣ) : 𝔸) = ((u⁻¹ : 𝔸ˣ) : 𝔸) * H := by
      calc (H : 𝔸) * ((u⁻¹ : 𝔸ˣ) : 𝔸)
          = ((u⁻¹ : 𝔸ˣ) : 𝔸) * ((u : 𝔸) * H) * ((u⁻¹ : 𝔸ˣ) : 𝔸) := by
            rw [← mul_assoc, u.inv_mul, one_mul]
        _ = ((u⁻¹ : 𝔸ˣ) : 𝔸) * H := by
            rw [hcomm, mul_assoc, mul_assoc, u.mul_inv, mul_one]
    have e1 : (H : 𝔸) * ((u : 𝔸) * Y * ((u⁻¹ : 𝔸ˣ) : 𝔸)) =
        (u : 𝔸) * ((H : 𝔸) * Y) * ((u⁻¹ : 𝔸ˣ) : 𝔸) := by
      rw [← mul_assoc, ← mul_assoc, ← hcomm, mul_assoc (u : 𝔸) (H : 𝔸) Y]
    have e2 : (u : 𝔸) * Y * ((u⁻¹ : 𝔸ˣ) : 𝔸) * H =
        (u : 𝔸) * (Y * H) * ((u⁻¹ : 𝔸ˣ) : 𝔸) := by
      rw [mul_assoc ((u : 𝔸) * Y), ← hcomm', ← mul_assoc, mul_assoc (u : 𝔸) Y (H : 𝔸)]
    rw [R.ad_apply, e1, e2, ← sub_mul, ← mul_sub, hYH H, mul_smul_comm, smul_mul_assoc]

/-- An element of `K` centralizing `𝔞` preserves the nilradical. -/
theorem ad_mem_nilradical_of_mem_compactLevi {k : R.maximalCompact} (hk : (k : G) ∈ P.leviSubgroup) {Y : 𝔸}
    (hY : Y ∈ P.nilradical) : R.ad k Y ∈ P.nilradical :=
  P.apply_mem_nilradical_of_rootSpace (R.ad k)
    (fun α hα _ hY' => (le_iSup₂ (f := fun α (_ : α ∈ P.positiveRoots) => P.rootSpace α) α hα)
      (P.ad_mem_rootSpace hk hY')) hY

/-- `[H, 𝔫] ⊆ 𝔫` for `H ∈ 𝔞`: `H Y - Y H = α(H) Y` on the root space `𝔤_α`. -/
theorem mul_sub_mul_mem_nilradical_of_mem_splitPart (H : P.splitPart) {Y : 𝔸}
    (hY : Y ∈ P.nilradical) : (H : 𝔸) * Y - Y * H ∈ P.nilradical :=
  P.apply_mem_nilradical_of_rootSpace
    (LinearMap.mulLeft ℝ (H : 𝔸) - LinearMap.mulRight ℝ (H : 𝔸))
    (fun α hα Y' hY' => by
      have h := ((P.mem_rootSpace_iff).mp hY').2 H
      simp only [LinearMap.sub_apply, LinearMap.mulLeft_apply, LinearMap.mulRight_apply, h]
      exact Submodule.smul_mem _ _
        (le_iSup₂ (f := fun α (_ : α ∈ P.positiveRoots) => P.rootSpace α) α hα hY')) hY

/-- `Ad(k)` preserves `𝔫_ℂ` for `k ∈ K` centralizing `𝔞`. -/
theorem pairAdjoint_mem_complexNilradical {k : R.maximalCompact}
    (hk : (k : G) ∈ P.leviSubgroup) {Y : R.complexLieAlgebra} (hY : Y ∈ P.complexNilradical) :
    R.pairAdjoint k Y ∈ P.complexNilradical := by
  refine Submodule.baseChange_apply_mem
    (R.maximalCompactAdjoint k : R.lieAlgebra →ₗ[ℝ] R.lieAlgebra) (fun Z hZ => ?_) hY
  show ((R.maximalCompactAdjoint k Z : R.lieAlgebra) : 𝔸) ∈ P.nilradical
  rw [RealReductiveGroup.coe_maximalCompactAdjoint, ← R.ad_apply]
  exact P.ad_mem_nilradical_of_mem_compactLevi hk hZ

/-- `Ad(k)` fixes `1 ⊗ H` for `H ∈ 𝔞` and `k ∈ K` centralizing `𝔞`. -/
theorem pairAdjoint_one_tmul_splitPart {k : R.maximalCompact} (hk : (k : G) ∈ P.leviSubgroup)
    (H : P.splitPart) :
    R.pairAdjoint k ((1 : ℂ) ⊗ₜ[ℝ] (⟨(H : 𝔸), P.splitPart_le H.2⟩ : R.lieAlgebra)) =
      (1 : ℂ) ⊗ₜ[ℝ] (⟨(H : 𝔸), P.splitPart_le H.2⟩ : R.lieAlgebra) := by
  rw [RealReductiveGroup.pairAdjoint_tmul]
  congr 1
  apply Subtype.ext
  rw [RealReductiveGroup.coe_maximalCompactAdjoint, ← R.ad_apply]
  exact (P.mem_leviSubgroup.mp hk) H H.2

/-- `⁅1 ⊗ H, 𝔫_ℂ⁆ ⊆ 𝔫_ℂ` for `H ∈ 𝔞`. -/
theorem lie_one_tmul_splitPart_mem_complexNilradical (H : P.splitPart)
    {Y : R.complexLieAlgebra} (hY : Y ∈ P.complexNilradical) :
    ⁅(1 : ℂ) ⊗ₜ[ℝ] (⟨(H : 𝔸), P.splitPart_le H.2⟩ : R.lieAlgebra), Y⁆ ∈
      P.complexNilradical := by
  rw [← LieAlgebra.ad_apply (R := ℂ)]
  obtain ⟨a, rfl⟩ := hY
  induction a using TensorProduct.inductionOn with
  | tmul c m =>
    rw [LinearMap.baseChange_tmul, LieAlgebra.ad_apply, LieAlgebra.ExtendScalars.bracket_tmul]
    refine Submodule.tmul_mem_baseChange_of_mem _ ?_
    show ((⁅(⟨(H : 𝔸), P.splitPart_le H.2⟩ : R.lieAlgebra), (m : R.lieAlgebra)⁆ :
      R.lieAlgebra) : 𝔸) ∈ P.nilradical
    rw [LieSubalgebra.coe_bracket, Ring.lie_def]
    exact P.mul_sub_mul_mem_nilradical_of_mem_splitPart H m.2
  | add a b ha hb =>
    rw [map_add, map_add]
    exact add_mem ha hb

/-- `⁅1 ⊗ H, 1 ⊗ H'⁆ = 0` for `H, H' ∈ 𝔞`, since `𝔞` is commutative. -/
theorem lie_one_tmul_splitPart (H H' : P.splitPart) :
    ⁅(1 : ℂ) ⊗ₜ[ℝ] (⟨(H : 𝔸), P.splitPart_le H.2⟩ : R.lieAlgebra),
      (1 : ℂ) ⊗ₜ[ℝ] (⟨(H' : 𝔸), P.splitPart_le H'.2⟩ : R.lieAlgebra)⁆ = 0 := by
  rw [LieAlgebra.ExtendScalars.bracket_tmul]
  have h : ⁅(⟨(H : 𝔸), P.splitPart_le H.2⟩ : R.lieAlgebra),
      (⟨(H' : 𝔸), P.splitPart_le H'.2⟩ : R.lieAlgebra)⁆ = 0 := by
    apply Subtype.ext
    rw [LieSubalgebra.coe_bracket, Ring.lie_def, P.commute _ H.2 _ H'.2, sub_self]
    rfl
  rw [h, TensorProduct.tmul_zero]

end ParabolicPair

namespace GKModule

variable (P : ParabolicPair R) (X : GKModule.{u, v, w} R)

/-- `Y x ∈ 𝔫_ℂ X` for `Y ∈ 𝔫_ℂ`. -/
theorem lieAction_mem_nilradicalPower_one {Y : R.complexLieAlgebra}
    (hY : Y ∈ P.complexNilradical) (x : X.Space) :
    X.lieAction Y x ∈ X.nilradicalPower P 1 := by
  rw [nilradicalPower_succ]
  exact Submodule.subset_span ⟨Y, hY, x, by rw [nilradicalPower_zero]; trivial, rfl⟩

/-- `𝔫_ℂ X` is stable under the elements of `K` centralizing `𝔞`. -/
theorem compactAction_mem_nilradicalPower_one {k : R.maximalCompact}
    (hk : (k : G) ∈ P.leviSubgroup) {x : X.Space} (hx : x ∈ X.nilradicalPower P 1) :
    X.compactAction k x ∈ X.nilradicalPower P 1 := by
  have hle : X.nilradicalPower P 1 ≤
      (X.nilradicalPower P 1).comap (X.compactAction k) := by
    conv_lhs => rw [nilradicalPower_succ]
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨Y, hY, z, -, rfl⟩
    show X.compactAction k (X.lieAction Y z) ∈ X.nilradicalPower P 1
    rw [X.compatible.2.2.2 k Y z]
    exact X.lieAction_mem_nilradicalPower_one P
      (P.pairAdjoint_mem_complexNilradical hk hY) _
  exact hle hx

/-- `𝔫_ℂ X` is stable under `1 ⊗ H` for `H ∈ 𝔞`:
`H (Y z) = Y (H z) + ⁅H, Y⁆ z` with `⁅H, Y⁆ ∈ 𝔫_ℂ`. -/
theorem lieAction_splitPart_mem_nilradicalPower_one (H : P.splitPart) {x : X.Space}
    (hx : x ∈ X.nilradicalPower P 1) :
    X.lieAction ((1 : ℂ) ⊗ₜ[ℝ] (⟨(H : 𝔸), P.splitPart_le H.2⟩ : R.lieAlgebra)) x ∈
      X.nilradicalPower P 1 := by
  set A : R.complexLieAlgebra :=
    (1 : ℂ) ⊗ₜ[ℝ] (⟨(H : 𝔸), P.splitPart_le H.2⟩ : R.lieAlgebra)
  have hle : X.nilradicalPower P 1 ≤ (X.nilradicalPower P 1).comap (X.lieAction A) := by
    conv_lhs => rw [nilradicalPower_succ]
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨Y, hY, z, -, rfl⟩
    show X.lieAction A (X.lieAction Y z) ∈ X.nilradicalPower P 1
    have h : X.lieAction A (X.lieAction Y z) =
        X.lieAction Y (X.lieAction A z) + X.lieAction ⁅A, Y⁆ z := by
      rw [LieHom.map_lie, Ring.lie_def, LinearMap.sub_apply, Module.End.mul_apply,
        Module.End.mul_apply, add_sub_cancel]
    rw [h]
    exact add_mem (X.lieAction_mem_nilradicalPower_one P hY _)
      (X.lieAction_mem_nilradicalPower_one P
        (P.lie_one_tmul_splitPart_mem_complexNilradical H hY) _)
  exact hle hx

/-- The elements of `K` centralizing `𝔞` commute with the action of `1 ⊗ H`, `H ∈ 𝔞`. -/
theorem compactAction_lieAction_splitPart {k : R.maximalCompact}
    (hk : (k : G) ∈ P.leviSubgroup) (H : P.splitPart) (x : X.Space) :
    X.compactAction k
        (X.lieAction ((1 : ℂ) ⊗ₜ[ℝ] (⟨(H : 𝔸), P.splitPart_le H.2⟩ : R.lieAlgebra)) x) =
      X.lieAction ((1 : ℂ) ⊗ₜ[ℝ] (⟨(H : 𝔸), P.splitPart_le H.2⟩ : R.lieAlgebra))
        (X.compactAction k x) := by
  rw [X.compatible.2.2.2 k]
  exact congrArg (fun Z => X.lieAction Z (X.compactAction k x))
    (P.pairAdjoint_one_tmul_splitPart hk H)

/-- The actions of `1 ⊗ H` and `1 ⊗ H'` commute for `H, H' ∈ 𝔞`. -/
theorem lieAction_splitPart_comm (H H' : P.splitPart) (x : X.Space) :
    X.lieAction ((1 : ℂ) ⊗ₜ[ℝ] (⟨(H : 𝔸), P.splitPart_le H.2⟩ : R.lieAlgebra))
        (X.lieAction ((1 : ℂ) ⊗ₜ[ℝ] (⟨(H' : 𝔸), P.splitPart_le H'.2⟩ : R.lieAlgebra)) x) =
      X.lieAction ((1 : ℂ) ⊗ₜ[ℝ] (⟨(H' : 𝔸), P.splitPart_le H'.2⟩ : R.lieAlgebra))
        (X.lieAction ((1 : ℂ) ⊗ₜ[ℝ] (⟨(H : 𝔸), P.splitPart_le H.2⟩ : R.lieAlgebra)) x) := by
  have h := congrArg (fun T : Module.End ℂ X.Space => T x)
    (X.lieAction.map_lie ((1 : ℂ) ⊗ₜ[ℝ] (⟨(H : 𝔸), P.splitPart_le H.2⟩ : R.lieAlgebra))
      ((1 : ℂ) ⊗ₜ[ℝ] (⟨(H' : 𝔸), P.splitPart_le H'.2⟩ : R.lieAlgebra)))
  simp only [P.lie_one_tmul_splitPart, map_zero, Ring.lie_def, LinearMap.sub_apply,
    Module.End.mul_apply, LinearMap.zero_apply] at h
  exact (sub_eq_zero.mp h.symm)

end GKModule

end Langlands.RealReductive

end
