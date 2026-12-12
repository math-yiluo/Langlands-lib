import Langlands.Geometry.FormalGroup.DieudonneModule
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.RingTheory.WittVector.Isocrystal

/-! # The isocrystal of an integral Dieudonné module -/

noncomputable section

universe u

open scoped Isocrystal TensorProduct

set_option autoImplicit false

namespace Langlands.DieudonneModule

variable {p : ℕ} [Fact p.Prime] {k : Type u} [Field k] [CharP k p] [PerfectRing k p]

local notation "W" => WittVector p k
local notation "WFrac" => FractionRing (WittVector p k)
local notation "σ" => WittVector.frobeniusEquiv p k
local notation "σL" => WittVector.FractionRing.frobenius p k
local notation "frac" e:max => (IsFractionRing.ringEquivOfRingEquiv (K := WFrac) (L := WFrac) e)

/-- Inverting `p` in the Witt module gives the space of the isocrystal. -/
abbrev RationalSpace (M : DieudonneModule p k) := WFrac ⊗[W] M.X

@[simp]
theorem finrank_rationalSpace (M : DieudonneModule p k) :
    Module.finrank WFrac M.RationalSpace = Module.finrank W M.X :=
  Module.finrank_baseChange

private def fractionSemilinear (e : W ≃+* W) : WFrac →ₛₗ[e.toRingHom] WFrac where
  toFun := frac e
  map_add' := map_add _
  map_smul' a b := by
    simp only [Algebra.smul_def, map_mul, IsFractionRing.ringEquivOfRingEquiv_algebraMap]
    rfl

private def extendSemilinear (M : DieudonneModule p k) (e : W ≃+* W)
    (f : M.X →ₛₗ[e.toRingHom] M.X) :
    M.RationalSpace →ₛₗ[(frac e).toRingHom] M.RationalSpace where
  toAddHom := (TensorProduct.map (fractionSemilinear e) f).toAddHom
  map_smul' a z := by
    change TensorProduct.map (fractionSemilinear e) f (a • z) =
      (frac e) a • TensorProduct.map (fractionSemilinear e) f z
    induction z using TensorProduct.inductionOn with
    | add z z' hz hz' => simp only [smul_add, map_add, hz, hz']
    | tmul b x =>
      simp only [TensorProduct.smul_tmul', TensorProduct.map_tmul]
      change (frac e) (a * b) ⊗ₜ[W] f x = ((frac e) a * (frac e) b) ⊗ₜ[W] f x
      rw [map_mul]

/-- The extended Frobenius on the rational Witt space. -/
def rationalFrobenius (M : DieudonneModule p k) : M.RationalSpace →ᶠˡ[p, k] M.RationalSpace :=
  extendSemilinear M σ M.F

/-- The extended Verschiebung on the rational Witt space. -/
def rationalVerschiebung (M : DieudonneModule p k) :
    M.RationalSpace →ₛₗ[(σL).symm.toRingHom] M.RationalSpace :=
  extendSemilinear M (σ).symm M.V

@[simp]
theorem rationalFrobenius_tmul (M : DieudonneModule p k) (a : WFrac) (x : M.X) :
    M.rationalFrobenius (a ⊗ₜ[W] x) = (σL) a ⊗ₜ[W] M.F x :=
  rfl

@[simp]
theorem rationalVerschiebung_tmul (M : DieudonneModule p k) (a : WFrac) (x : M.X) :
    M.rationalVerschiebung (a ⊗ₜ[W] x) = (σL).symm a ⊗ₜ[W] M.V x :=
  rfl

theorem rationalFV (M : DieudonneModule p k) (x : M.RationalSpace) :
    M.rationalFrobenius (M.rationalVerschiebung x) = (p : WFrac) • x := by
  induction x using TensorProduct.inductionOn with
  | add x y hx hy => simp only [map_add, smul_add, hx, hy]
  | tmul a x =>
    rw [rationalVerschiebung_tmul, rationalFrobenius_tmul, RingEquiv.apply_symm_apply, M.FV,
      TensorProduct.tmul_smul, ← algebraMap_smul WFrac (p : W), map_natCast]

theorem rationalVF (M : DieudonneModule p k) (x : M.RationalSpace) :
    M.rationalVerschiebung (M.rationalFrobenius x) = (p : WFrac) • x := by
  induction x using TensorProduct.inductionOn with
  | add x y hx hy => simp only [map_add, smul_add, hx, hy]
  | tmul a x =>
    rw [rationalFrobenius_tmul, rationalVerschiebung_tmul, RingEquiv.symm_apply_apply, M.VF,
      TensorProduct.tmul_smul, ← algebraMap_smul WFrac (p : W), map_natCast]

/-- The rational Witt space has bijective semilinear Frobenius. -/
instance (M : DieudonneModule p k) : WittVector.Isocrystal p k M.RationalSpace where
  toModule := inferInstanceAs (Module WFrac (WFrac ⊗[W] M.X))
  frob := LinearEquiv.ofBijective M.rationalFrobenius ⟨by
    intro x y heq
    exact smul_right_injective M.RationalSpace (WittVector.FractionRing.p_nonzero p k)
      (by simpa only [M.rationalVF] using congrArg M.rationalVerschiebung heq), by
    intro x
    refine ⟨M.rationalVerschiebung ((p : WFrac)⁻¹ • x), ?_⟩
    rw [M.rationalFV, smul_inv_smul₀ (WittVector.FractionRing.p_nonzero p k)]⟩

/-- Integral Dieudonné homomorphisms induce homomorphisms of isocrystals. -/
def isocrystalMap {M N : DieudonneModule p k} (f : M.Hom N) :
    M.RationalSpace →ᶠⁱ[p, k] N.RationalSpace where
  toLinearMap := f.val.baseChange WFrac
  frob_equivariant x := by
    change N.rationalFrobenius (f.val.baseChange WFrac x) =
      f.val.baseChange WFrac (M.rationalFrobenius x)
    induction x using TensorProduct.inductionOn with
    | add x y hx hy => simp only [map_add, hx, hy]
    | tmul a x =>
      simp only [LinearMap.baseChange_tmul, rationalFrobenius_tmul, f.property.1 x]

@[simp]
theorem isocrystalMap_tmul {M N : DieudonneModule p k} (f : M.Hom N) (a : WFrac) (x : M.X) :
    (isocrystalMap f).toLinearMap (a ⊗ₜ[W] x) = a ⊗ₜ[W] f.val x :=
  rfl

end Langlands.DieudonneModule
