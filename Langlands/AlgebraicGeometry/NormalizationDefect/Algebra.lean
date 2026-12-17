import Langlands.AlgebraicGeometry.FibrewiseNormalizationDefect
import Mathlib.LinearAlgebra.Dual.BaseChange
import Mathlib.RingTheory.LocalRing.Module
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dual.Lemmas

/-! # Fixed submodules and specialization over local rings -/

noncomputable section
open TensorProduct
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Langlands.AlgebraicGeometry.Defect

variable {G : Type*} [Group G] {R K : Type*} [CommRing R] [Field K]
  {M N : Type*} [AddCommGroup M] [Module R M] [AddCommGroup N] [Module K N]

/-- Intersection of fixed submodules. -/
def fixed (a : G → M →ₗ[R] M) : Submodule R M :=
  ⨅ g, LinearMap.ker (a g - LinearMap.id)

omit [Group G] in
theorem mem_fixed (a : G → M →ₗ[R] M) (m : M) : m ∈ fixed a ↔ ∀ g, a g m = m := by
  simp [fixed, Submodule.mem_iInf, sub_eq_zero]

section Average
variable [IsLocalRing R] [Algebra R K] [Finite G]

/-- The fixed part of a finite free module over a local ring has the same
rank after any extension to a field, provided the group order is a unit. -/
theorem fixed_rank [Module.Free R M] [Module.Finite R M]
    (a : G → M →ₗ[R] M) (ha : ∀ g h x, a (g*h) x = a g (a h x))
    (hu : IsUnit (Nat.card G : R)) (b : G → N →ₗ[K] N) (e : K ⊗[R] M ≃ₗ[K] N)
    (he : ∀ g x, e (1 ⊗ₜ[R] a g x) = b g (e (1 ⊗ₜ[R] x))) :
    Module.finrank K (fixed b) = Module.finrank R (fixed a) := by
  classical
  let := Fintype.ofFinite G
  rw [Nat.card_eq_fintype_card] at hu
  obtain ⟨c, hc⟩ := isUnit_iff_exists_inv'.mp hu
  let p : M →ₗ[R] M := c • ∑ g, a g
  have hp (x : M) : p x ∈ fixed a := by
    apply (mem_fixed a _).mpr
    intro g
    simp only [p, LinearMap.smul_apply, LinearMap.sum_apply, map_smul, map_sum, ← ha]
    rw [Function.Bijective.sum_comp (Group.mulLeft_bijective g) (fun h => a h x)]
  have hid (x : fixed a) : p x = x := by
    simp only [p, LinearMap.smul_apply, LinearMap.sum_apply, (mem_fixed a _).mp x.2,
      Finset.sum_const, Finset.card_univ, ← Nat.cast_smul_eq_nsmul R _ (x : M), smul_smul, hc,
      one_smul]
  let s := p.codRestrict (fixed a) hp
  let i := (fixed a).subtype
  have hsi : s ∘ₗ i = LinearMap.id := LinearMap.ext fun x => Subtype.ext (hid x)
  have : Module.Projective R (fixed a) := Module.Projective.of_split i s hsi
  have : Module.Finite R (fixed a) := Module.Finite.of_surjective s
    (fun x => ⟨i x, DFunLike.congr_fun hsi x⟩)
  have : Module.Free R (fixed a) := Module.free_of_flat_of_isLocalRing
  let j := e.toLinearMap ∘ₗ i.baseChange K
  have hj : Function.Injective j := by
    have h : s.baseChange K ∘ₗ i.baseChange K = LinearMap.id := by
      rw [← LinearMap.baseChange_comp, hsi, LinearMap.baseChange_id]
    exact e.injective.comp (Function.LeftInverse.injective
      (show Function.LeftInverse (s.baseChange K) (i.baseChange K) from
        fun x => DFunLike.congr_fun h x))
  have ht (g : G) (x : K ⊗[R] M) : e ((a g).baseChange K x) = b g (e x) := by
    induction x using TensorProduct.inductionOn with
    | add x y hx hy => simp only [map_add, hx, hy]
    | tmul k m =>
      rw [← one_mul k, mul_comm, ← smul_eq_mul, ← smul_tmul', map_smul, map_smul,
        LinearMap.baseChange_tmul, he, map_smul, map_smul]
  have hfix : LinearMap.range j = fixed b := by
    ext y
    rw [mem_fixed]
    constructor
    · rintro ⟨x, rfl⟩ g
      have h : a g ∘ₗ i = i := LinearMap.ext fun x => (mem_fixed a _).mp x.2 g
      change b g (e (i.baseChange K x)) = e (i.baseChange K x)
      rw [← ht, ← LinearMap.comp_apply, ← LinearMap.baseChange_comp, h]
    · intro hy
      obtain ⟨x, rfl⟩ := e.surjective y
      have hx (g : G) : (a g).baseChange K x = x := e.injective ((ht g x).trans (hy g))
      refine ⟨s.baseChange K x, ?_⟩
      change e (i.baseChange K (s.baseChange K x)) = e x
      rw [← LinearMap.comp_apply, ← LinearMap.baseChange_comp, show i ∘ₗ s = p from rfl]
      congr 1
      change (LinearMap.baseChangeHom R K M M (c • ∑ g, a g)) x = x
      rw [map_smul, map_sum, LinearMap.smul_apply, LinearMap.sum_apply]
      simp only [show ∀ g, LinearMap.baseChangeHom R K M M (a g) x = x from hx,
        Finset.sum_const, Finset.card_univ, ← Nat.cast_smul_eq_nsmul R _ x, smul_smul, hc,
        one_smul]
  rw [← hfix, ← (LinearEquiv.ofInjective j hj).finrank_eq, Module.finrank_baseChange]

end Average

variable {L : Type*} [AddCommGroup L] (κ : G →* (L ≃ₗ[ℤ] L))

/-- The diagonal action on the tensor product with the dual lattice. -/
def diagonal (a : G → M →ₗ[R] M) (g : G) :
    (Module.Dual R (R ⊗[ℤ] L) ⊗[R] M) →ₗ[R] (Module.Dual R (R ⊗[ℤ] L) ⊗[R] M) :=
  TensorProduct.map ((κ g⁻¹).baseChange ℤ R L L).dualMap.toLinearMap (a g)

theorem diagonal_mul (a : G → M →ₗ[R] M) (ha : ∀ g h x, a (g*h) x = a g (a h x))
    (g h : G) (x : Module.Dual R (R ⊗[ℤ] L) ⊗[R] M) :
    diagonal κ a (g*h) x = diagonal κ a g (diagonal κ a h x) := by
  induction x using TensorProduct.inductionOn with
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul v m =>
    unfold diagonal
    rw [mul_inv_rev, map_mul, LinearEquiv.baseChange_mul, map_tmul, map_tmul, map_tmul, ha]
    rfl

variable [Algebra R K] [Module.Free ℤ L] [Module.Finite ℤ L]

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

/-- Specialization of the diagonal invariants, including the change of dual. -/
theorem diagonal_rank [IsLocalRing R] [Finite G] [Module.Free R M] [Module.Finite R M]
    (a : G → M →ₗ[R] M) (ha : ∀ g h x, a (g*h) x = a g (a h x))
    (hu : IsUnit (Nat.card G : R)) (b : G → N →ₗ[K] N) (e : K ⊗[R] M ≃ₗ[K] N)
    (he : ∀ g x, e (1 ⊗ₜ[R] a g x) = b g (e (1 ⊗ₜ[R] x))) :
    Module.finrank K (fixed (R := K) (M := Module.Dual K (K ⊗[ℤ] L) ⊗[K] N) (diagonal κ b)) = Module.finrank R (fixed (R := R) (M := Module.Dual R (R ⊗[ℤ] L) ⊗[R] M) (diagonal κ a)) := by
  refine fixed_rank (M := Module.Dual R (R ⊗[ℤ] L) ⊗[R] M)
    (N := Module.Dual K (K ⊗[ℤ] L) ⊗[K] N) _ (diagonal_mul κ a ha) hu _
    (AlgebraTensorModule.distribBaseChange R K _ _ ≪≫ₗ TensorProduct.congr (dualEquiv R K L) e) ?_
  intro g x
  induction x using TensorProduct.inductionOn with
  | add x y hx hy => simp only [map_add, tmul_add, hx, hy]
  | tmul v m =>
    simp only [diagonal, LinearEquiv.trans_apply, map_tmul,
      AlgebraTensorModule.distribBaseChange_tmul, TensorProduct.congr_tmul, he]
    congr 1
    apply (TensorProduct.isBaseChange ℤ L K).algHom_ext
    intro l
    change dualEquiv R K L (1 ⊗ₜ[R] _) (1 ⊗ₜ[ℤ] l) =
      dualLatticeAction K κ g (dualEquiv R K L (1 ⊗ₜ[R] v)) (1 ⊗ₜ[ℤ] l)
    rw [dualLatticeAction_apply, dualEquiv_apply, dualEquiv_apply]
    change algebraMap R K (v (((κ g⁻¹).baseChange ℤ R L L) (1 ⊗ₜ[ℤ] l))) = _
    rw [LinearEquiv.baseChange_tmul]

end Langlands.AlgebraicGeometry.Defect
