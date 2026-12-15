import Langlands.Shimura.PEL.HarrisKottwitzVirtualWittValuation
import Mathlib.LinearAlgebra.FreeModule.Finite.Quotient
import Mathlib.LinearAlgebra.Determinant
import Mathlib.LinearAlgebra.Matrix.Nondegenerate
import Mathlib.RingTheory.OrderOfVanishing.Basic

/-! # Witt lattice indices and determinant orders -/

noncomputable section
open IsDedekindDomain IsLocalRing
open scoped WithZero NumberField

set_option autoImplicit false
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Langlands.Shimura.PEL.KottwitzPointCount
open KottwitzLocal KottwitzUnramified

variable (p : ℕ) [Fact p.Prime] (k : Type) [Field k] [CharP k p] [PerfectRing k p]
local notation "W" => WittVector p k
local notation "F" => FractionRing W
local notation "ι" => algebraMap W F

/-- Cokernel length as an integer, with infinite length assigned zero. -/
def wittIndex {M N : Type*} [AddCommGroup M] [AddCommGroup N] [Module W M] [Module W N]
    (φ : M →ₗ[W] N) : ℤ := (Module.length W (N ⧸ LinearMap.range φ)).toNat

private theorem ord_det {R M : Type*} [CommRing R] [IsDomain R] [IsPrincipalIdealRing R]
    [AddCommGroup M] [Module R M] [Module.Free R M] [Module.Finite R M]
    (φ : M →ₗ[R] M) (hinj : Function.Injective φ) :
    LinearMap.det φ ≠ 0 ∧ Ring.ord R (LinearMap.det φ) =
      Module.length R (M ⧸ LinearMap.range φ) := by
  classical
  let b := Module.Free.chooseBasis R M
  let N := LinearMap.range φ
  let e : M ≃ₗ[R] N := LinearEquiv.ofInjective φ hinj
  have h : Module.finrank R N = Module.finrank R M := e.finrank_eq.symm
  let a := Submodule.smithNormalFormCoeffs b h
  let b' := Submodule.smithNormalFormTopBasis b h
  let ab := Submodule.smithNormalFormBotBasis b h
  have ab_eq := Submodule.smithNormalFormBotBasis_def b h
  let e' : M ≃ₗ[R] N := b'.equiv ab (Equiv.refl _)
  let f : M →ₗ[R] M := N.subtype.comp (e' : M →ₗ[R] N)
  have ha : ∀ i, f (b' i) = a i • b' i := by
    intro i
    change (b'.equiv ab (Equiv.refl _) (b' i) : M) = _
    rw [b'.equiv_apply, Equiv.refl_apply]
    exact ab_eq i
  have hdetf : LinearMap.det f = ∏ i, a i := by
    rw [← LinearMap.det_toMatrix b', ← Matrix.det_diagonal]
    congr 1
    ext i j
    rw [LinearMap.toMatrix_apply, ha, map_smul, Module.Basis.repr_self, Finsupp.smul_single,
      smul_eq_mul, mul_one]
    by_cases hij : i = j
    · rw [hij, Matrix.diagonal_apply_eq, Finsupp.single_eq_same]
    · rw [Matrix.diagonal_apply_ne _ hij, Finsupp.single_eq_of_ne hij]
  have hassoc : Associated (LinearMap.det φ) (LinearMap.det f) :=
    LinearMap.associated_det_comp_equiv N.subtype e e'
  have ha0 : ∀ i, a i ≠ 0 := Submodule.smithNormalFormCoeffs_ne_zero b h
  constructor
  · rw [Ne, hassoc.eq_zero_iff, hdetf]
    exact Finset.prod_ne_zero_iff.mpr fun i _ => ha0 i
  have hprod (s : Finset (Module.Free.ChooseBasisIndex R M)) :
      Ring.ord R (∏ i ∈ s, a i) = ∑ i ∈ s, Ring.ord R (a i) := by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert i s hi ih =>
      rw [Finset.prod_insert hi, Finset.sum_insert hi,
        Ring.ord_mul' R (mem_nonZeroDivisors_of_ne_zero (ha0 i)), ih]
  rw [Ring.ord_eq_of_associated hassoc, hdetf, hprod,
    (Submodule.quotientEquivPiSpan N b h).length_eq, Module.length_pi_of_fintype]
  rfl

theorem wittOrder_integral {x : W} (hx : x ≠ 0) :
    wittOrder p k (ι x) = (Ring.ord W x).toNat := by
  obtain ⟨n, u, rfl⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible hx
    (WittVector.irreducible p)
  rw [Ring.ord_mul_of_isUnit_left u.isUnit, Ring.ord_pow
    (mem_nonZeroDivisors_of_ne_zero (WittVector.irreducible p (k := k)).ne_zero),
    Ring.ord_of_irreducible (WittVector.irreducible p)]
  simp [wittOrder, map_mul, map_pow, wittValuation_unit, wittValuation_p,
    nsmul_eq_mul]

variable {M N : Type*} [AddCommGroup M] [AddCommGroup N]
  [Module (WittVector p k) M] [Module (WittVector p k) N]

theorem wittOrder_det_eq_index [Module.Free W M] [Module.Finite W M]
    (φ : M →ₗ[W] M) (hφ : LinearMap.det φ ≠ 0) :
    wittOrder p k (ι (LinearMap.det φ)) = wittIndex p k φ := by
  classical
  let b := Module.Free.chooseBasis W M
  have hinj : Function.Injective φ := by
    intro x y hxy
    have h : ⇑(b.repr (φ x)) = ⇑(b.repr (φ y)) := by rw [hxy]
    rw [← LinearMap.toMatrix_mulVec_repr b b φ, ← LinearMap.toMatrix_mulVec_repr b b φ] at h
    have hdet : (LinearMap.toMatrix b b φ).det ≠ 0 := by rwa [LinearMap.det_toMatrix]
    have := Matrix.mulVec_injective_of_det_ne_zero hdet h
    exact b.repr.injective (Finsupp.ext fun i => congrFun this i)
  rw [wittOrder_integral p k hφ, (ord_det φ hinj).2, wittIndex]

theorem wittOrder_matrix_eq_index {I : Type*} [Fintype I] [DecidableEq I]
    (b : Module.Basis I W M) (c : Module.Basis I W N) (φ : M →ₗ[W] N)
    (hinj : Function.Injective φ) :
    (LinearMap.toMatrix b c φ).det ≠ 0 ∧
      wittOrder p k (ι (LinearMap.toMatrix b c φ).det) = wittIndex p k φ := by
  let e := c.equiv b (Equiv.refl _)
  let ψ := φ.comp e.toLinearMap
  let := Module.Free.of_basis c
  let := Module.Finite.of_basis c
  have h : LinearMap.toMatrix b c φ = LinearMap.toMatrix c c ψ := by
    ext i j
    simp [LinearMap.toMatrix_apply, ψ, e]
  have hψ := (ord_det ψ (hinj.comp e.injective)).1
  rw [h, LinearMap.det_toMatrix, wittOrder_det_eq_index p k ψ hψ]
  exact ⟨hψ, by rw [wittIndex, wittIndex, show LinearMap.range ψ = LinearMap.range φ from
    LinearMap.range_comp_of_range_eq_top _ e.range]⟩

end Langlands.Shimura.PEL.KottwitzPointCount
