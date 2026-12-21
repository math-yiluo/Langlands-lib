import Langlands.AlgebraicGeometry.NormalizationDefect.Algebra
import Mathlib.LinearAlgebra.TensorProduct.Pi
import Mathlib.RingTheory.Flat.TorsionFree

/-! # Fixed spaces over the two fields of a valuation comparison -/

noncomputable section
open TensorProduct
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Langlands.AlgebraicGeometry.DefectSpecialization
open Defect

variable {R K F M P N W : Type*} [CommRing R] [Field K] [Field F]
  [Algebra R K] [Algebra R F] [AddCommGroup M] [Module R M] [AddCommGroup P] [Module R P]
  [AddCommGroup N] [Module K N] [AddCommGroup W] [Module F W]

private lemma range_change (d : M →ₗ[R] P) (K : Type*) [Field K] [Algebra R K] :
    (d.baseChange K).range = (d.range.subtype.baseChange K).range := by
  have hs : Function.Surjective (d.rangeRestrict.baseChange K) :=
    LinearMap.lTensor_surjective K (LinearMap.range_eq_top.mp d.range_rangeRestrict)
  rw [← LinearMap.range_comp_of_range_eq_top (d.range.subtype.baseChange K)
    (LinearMap.range_eq_top.mpr hs), ← LinearMap.baseChange_comp, LinearMap.subtype_comp_rangeRestrict]

private lemma kernel_le [IsDomain R] [ValuationRing R] [Module.Flat R K]
    [Module.Free R M] [Module.Finite R M] [Module.Flat R P]
    (d : M →ₗ[R] P) :
    Module.finrank K (d.baseChange K).ker ≤ Module.finrank F (d.baseChange F).ker := by
  have : Module.Flat R d.range := by
    rw [Module.Flat.flat_iff_torsion_eq_bot_of_isBezout, eq_bot_iff]
    intro x hx
    obtain ⟨⟨r, hr⟩, h⟩ := (Submodule.mem_torsion_iff x).mp hx
    apply Subtype.ext
    apply Module.Flat.isSMulRegular_of_nonZeroDivisors (M := P) hr
    exact congrArg Subtype.val h |>.trans (smul_zero r).symm
  have : Module.Free R d.range := Module.free_of_flat_of_isLocalRing
  have hi : Function.Injective (d.range.subtype.baseChange K) :=
    Module.Flat.lTensor_preserves_injective_linearMap (M := K) _ (Submodule.subtype_injective _)
  have hk := (d.baseChange K).finrank_range_add_finrank_ker
  have hf := (d.baseChange F).finrank_range_add_finrank_ker
  have hl := (d.range.subtype.baseChange F).finrank_range_le
  rw [range_change, LinearMap.finrank_range_of_inj hi, Module.finrank_baseChange,
    Module.finrank_baseChange] at hk
  rw [range_change, Module.finrank_baseChange] at hf
  rw [Module.finrank_baseChange] at hl
  omega

variable {G : Type*} [Finite G]

private lemma compare_kernel (a : G → M →ₗ[R] M) (b : G → N →ₗ[K] N)
    (e : K ⊗[R] M →ₗ[K] N) (hi : Function.Injective e)
    (he : ∀ g x, e (1 ⊗ₜ[R] a g x) = b g (e (1 ⊗ₜ[R] x))) :
    let d := LinearMap.pi fun g => a g - LinearMap.id
    ∃ i : (d.baseChange K).ker →ₗ[K] fixed b,
      Function.Injective i ∧ (Function.Surjective e → Function.Surjective i) := by
  classical
  let := Fintype.ofFinite G
  intro d
  let p := piRight R K K (fun _ : G => M)
  have hp (x : K ⊗[R] M) (g : G) :
      e (p (d.baseChange K x) g) = b g (e x) - e x := by
    induction x using TensorProduct.inductionOn with
    | add x y hx hy => simp only [map_add, Pi.add_apply, hx, hy]; abel
    | tmul k m =>
      rw [← one_mul k, mul_comm, ← smul_eq_mul, ← smul_tmul']
      simp only [map_smul, Pi.smul_apply, LinearMap.baseChange_tmul, p, piRight_apply,
        piRightHom_tmul, d, LinearMap.pi_apply, LinearMap.sub_apply, LinearMap.id_apply,
        tmul_sub, map_sub, he, smul_sub]
  have h (x : K ⊗[R] M) : x ∈ (d.baseChange K).ker ↔ e x ∈ fixed b := by
    rw [LinearMap.mem_ker, ← p.injective.eq_iff, map_zero, funext_iff, mem_fixed]
    exact forall_congr' fun g => by
      rw [← hi.eq_iff, hp, Pi.zero_apply, map_zero, sub_eq_zero]
  exact ⟨(e ∘ₗ (d.baseChange K).ker.subtype).codRestrict _ (fun x => (h x).mp x.2),
    fun _ _ heq => Subtype.ext (hi (congrArg Subtype.val heq)), fun hs y => by
      obtain ⟨x, hx⟩ := hs y
      exact ⟨⟨x, (h x).mpr (hx.symm ▸ y.2)⟩, Subtype.ext hx⟩⟩

private def Compares (a : G → M →ₗ[R] M) (b : G → N →ₗ[K] N) (full : Prop) : Prop :=
  ∃ e : K ⊗[R] M →ₗ[K] N, Function.Injective e ∧ (full → Function.Surjective e) ∧
    ∀ g x, e (1 ⊗ₜ[R] a g x) = b g (e (1 ⊗ₜ[R] x))

set_option backward.isDefEq.respectTransparency true in
set_option backward.isDefEq.respectTransparency.types true in
private theorem fixed_le [IsDomain R] [ValuationRing R] [Module.Flat R K]
    [Module.Free R M] [Module.Finite R M] [Module.Finite F W]
    (a : G → M →ₗ[R] M) (b : G → N →ₗ[K] N) (c : G → W →ₗ[F] W)
    (u : Compares a b True) (v : Compares a c False) :
    Module.finrank K (fixed b) ≤ Module.finrank F (fixed c) := by
  classical
  let := Fintype.ofFinite G
  obtain ⟨e, hi, hu, he⟩ := u
  obtain ⟨f, hj, -, hf⟩ := v
  obtain ⟨i, hii, his⟩ := compare_kernel a b e hi he
  obtain ⟨j, hji, -⟩ := compare_kernel a c f hj hf
  have : Module.Free R (G → M) := inferInstance
  have h := kernel_le (K := K) (F := F) (R := R) (M := M) (P := G → M)
    (LinearMap.pi fun g => a g - LinearMap.id)
  exact (LinearEquiv.ofBijective i ⟨hii, his (hu trivial)⟩).finrank_eq.ge.trans
    (h.trans (LinearMap.finrank_le_finrank_of_injective (f := j) hji))

variable [Group G] {L : Type*} [AddCommGroup L] [Module.Free ℤ L] [Module.Finite ℤ L]
    (κ : G →* (L ≃ₗ[ℤ] L))

private def dualEquiv (R K L : Type*) [CommRing R] [Field K] [Algebra R K]
    [AddCommGroup L] [Module.Free ℤ L] [Module.Finite ℤ L] :
    K ⊗[R] Module.Dual R (R ⊗[ℤ] L) ≃ₗ[K] Module.Dual K (K ⊗[ℤ] L) :=
  (TensorProduct.isBaseChange R (R ⊗[ℤ] L) K).toDualBaseChange ≪≫ₗ
    Module.Dual.congr (AlgebraTensorModule.cancelBaseChange ℤ R K K L)

private lemma dualEquiv_apply (v : Module.Dual R (R ⊗[ℤ] L)) (l : L) :
    dualEquiv R K L (1 ⊗ₜ[R] v) (1 ⊗ₜ[ℤ] l) = algebraMap R K (v (1 ⊗ₜ[ℤ] l)) := by
  change (TensorProduct.isBaseChange R (R ⊗[ℤ] L) K).toDualBaseChange (1 ⊗ₜ[R] v)
    ((AlgebraTensorModule.cancelBaseChange ℤ R K K L).symm (1 ⊗ₜ[ℤ] l)) = _
  rw [AlgebraTensorModule.cancelBaseChange_symm_tmul]
  exact ((TensorProduct.isBaseChange R (R ⊗[ℤ] L) K).toDualBaseChange_tmul 1 v
    (1 ⊗ₜ[ℤ] l)).trans (one_mul _)

omit [Finite G] in
private lemma tensor_comparison (a : G → M →ₗ[R] M) (b : G → N →ₗ[K] N)
    {full : Prop} (h : Compares a b full) :
    Compares (R := R) (K := K) (M := Module.Dual R (R ⊗[ℤ] L) ⊗[R] M)
      (N := Module.Dual K (K ⊗[ℤ] L) ⊗[K] N) (diagonal κ a) (diagonal κ b) full := by
  obtain ⟨e, hi, hu, he⟩ := h
  let i := AlgebraTensorModule.distribBaseChange R K (Module.Dual R (R ⊗[ℤ] L)) M
  let j := dualEquiv R K L
  refine ⟨TensorProduct.map j.toLinearMap e ∘ₗ i.toLinearMap,
    (TensorProduct.map_injective_of_flat_flat _ _ j.injective hi).comp i.injective,
    fun hs => (TensorProduct.map_surjective j.surjective (hu hs)).comp i.surjective, ?_⟩
  intro g x
  induction x using TensorProduct.inductionOn with
  | add x y hx hy => simp only [map_add, tmul_add, hx, hy]
  | tmul v m =>
    simp only [diagonal, LinearMap.comp_apply, LinearEquiv.coe_coe, i, j, map_tmul,
      AlgebraTensorModule.distribBaseChange_tmul, he]
    congr 1
    apply (TensorProduct.isBaseChange ℤ L K).algHom_ext
    intro l
    change dualEquiv R K L (1 ⊗ₜ[R] _) (1 ⊗ₜ[ℤ] l) =
      dualLatticeAction K κ g (dualEquiv R K L (1 ⊗ₜ[R] v)) (1 ⊗ₜ[ℤ] l)
    rw [dualLatticeAction_apply, dualEquiv_apply, dualEquiv_apply]
    change algebraMap R K (v (((κ g⁻¹).baseChange ℤ R L L) (1 ⊗ₜ[ℤ] l))) = _
    rw [LinearEquiv.baseChange_tmul]

/-- A bijective comparison on the flat field fibre and an injective comparison
on another field fibre suffice to compare the dimensions of diagonal invariants. -/
theorem diagonal_le [IsDomain R] [ValuationRing R] [Module.Flat R K]
    [Module.Free R M] [Module.Finite R M] [Module.Finite F W]
    (a : G → M →ₗ[R] M) (b : G → N →ₗ[K] N) (c : G → W →ₗ[F] W)
    (e : K ⊗[R] M →ₗ[K] N) (f : F ⊗[R] M →ₗ[F] W)
    (hi : Function.Bijective e) (hj : Function.Injective f)
    (he : ∀ g x, e (1 ⊗ₜ[R] a g x) = b g (e (1 ⊗ₜ[R] x)))
    (hf : ∀ g x, f (1 ⊗ₜ[R] a g x) = c g (f (1 ⊗ₜ[R] x))) :
    Module.finrank K (fixed (R := K) (M := Module.Dual K (K ⊗[ℤ] L) ⊗[K] N) (diagonal (R := K) (M := N) κ b)) ≤
    Module.finrank F (fixed (R := F) (M := Module.Dual F (F ⊗[ℤ] L) ⊗[F] W) (diagonal (R := F) (M := W) κ c)) := by
  have h := fixed_le (R := R) (K := K) (F := F) (M := Module.Dual R (R ⊗[ℤ] L) ⊗[R] M)
    (N := Module.Dual K (K ⊗[ℤ] L) ⊗[K] N) (W := Module.Dual F (F ⊗[ℤ] L) ⊗[F] W)
    (diagonal (R := R) (M := M) κ a) (diagonal (R := K) (M := N) κ b) (diagonal (R := F) (M := W) κ c)
  have hb := tensor_comparison κ a b (full := True) ⟨e, hi.1, fun _ => hi.2, he⟩
  have hc := tensor_comparison κ a c (full := False) ⟨f, hj, False.elim, hf⟩
  have H := h hb hc
  exact H

end Langlands.AlgebraicGeometry.DefectSpecialization
