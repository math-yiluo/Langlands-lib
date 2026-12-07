import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.RingTheory.WittVector.Compare
import Mathlib.RingTheory.WittVector.Frobenius

/-! # Integral Dieudonné modules over a perfect field -/

noncomputable section

universe u

namespace Langlands

variable (p : ℕ) [Fact p.Prime] (k : Type u) [Field k] [CharP k p] [PerfectRing k p]

/-- A finite free module over the Witt ring with Frobenius and Verschiebung. -/
structure DieudonneModule where
  X : Type u
  [addCommGroup : AddCommGroup X]
  [module : Module (WittVector p k) X]
  [finite : Module.Finite (WittVector p k) X]
  [free : Module.Free (WittVector p k) X]
  F : X →ₛₗ[(WittVector.frobeniusEquiv p k).toRingHom] X
  V : X →ₛₗ[(WittVector.frobeniusEquiv p k).symm.toRingHom] X
  FV : ∀ x, F (V x) = (p : WittVector p k) • x
  VF : ∀ x, V (F x) = (p : WittVector p k) • x

attribute [instance] DieudonneModule.addCommGroup DieudonneModule.module
  DieudonneModule.finite DieudonneModule.free

namespace DieudonneModule

local notation "W" => WittVector p k
local notation "σ" => WittVector.frobeniusEquiv p k

/-- The prime-field map on Witt vectors, with the source identified with `ℤ_p`. -/
def padicToWitt : ℤ_[p] →+* W :=
  (WittVector.map (ZMod.castHom (dvd_refl p) k)).comp (WittVector.fromPadicInt p)

private theorem frobenius_padic (a : ℤ_[p]) :
    σ (padicToWitt p k a) = padicToWitt p k a := by
  ext n
  change (WittVector.frobenius (padicToWitt p k a)).coeff n = _
  rw [WittVector.coeff_frobenius_charP]
  simp only [padicToWitt, RingHom.comp_apply, WittVector.map_coeff, ← map_pow, ZMod.pow_card]

variable {p k}

/-- A Witt-linear map intertwines the operators if it commutes with both of them. -/
def Intertwines (M N : DieudonneModule p k) (f : M.X →ₗ[W] N.X) : Prop :=
  (∀ x, f (M.F x) = N.F (f x)) ∧ ∀ x, f (M.V x) = N.V (f x)

private local instance (M N : DieudonneModule p k) : Module ℤ_[p] (M.X →ₗ[W] N.X) :=
  Module.compHom _ (padicToWitt p k)

/-- The `ℤ_p`-submodule of Witt-linear maps commuting with both operators. -/
def homSubmodule (M N : DieudonneModule p k) : Submodule ℤ_[p] (M.X →ₗ[W] N.X) where
  carrier := {f | M.Intertwines N f}
  zero_mem' := by
    exact ⟨fun _ => N.F.map_zero.symm, fun _ => N.V.map_zero.symm⟩
  add_mem' := by
    intro f g hf hg
    change M.Intertwines N f at hf
    change M.Intertwines N g at hg
    constructor
    · intro x
      simp only [LinearMap.add_apply, N.F.map_add, hf.1 x, hg.1 x]
    · intro x
      simp only [LinearMap.add_apply, N.V.map_add, hf.2 x, hg.2 x]
  smul_mem' := by
    intro a f hf
    change M.Intertwines N f at hf
    change M.Intertwines N (padicToWitt p k a • f)
    have hσ := frobenius_padic p k a
    have hσinv : (σ).symm (padicToWitt p k a) = padicToWitt p k a :=
      (RingEquiv.symm_apply_eq _).mpr hσ.symm
    constructor
    · intro x
      change padicToWitt p k a • f (M.F x) = N.F (padicToWitt p k a • f x)
      rw [hf.1 x, N.F.map_smulₛₗ]
      change padicToWitt p k a • N.F (f x) = σ (padicToWitt p k a) • N.F (f x)
      rw [hσ]
    · intro x
      change padicToWitt p k a • f (M.V x) = N.V (padicToWitt p k a • f x)
      rw [hf.2 x, N.V.map_smulₛₗ]
      change padicToWitt p k a • N.V (f x) = (σ).symm (padicToWitt p k a) • N.V (f x)
      rw [hσinv]

/-- Morphisms of integral Dieudonné modules, with their canonical `ℤ_p`-module structure. -/
abbrev Hom (M N : DieudonneModule p k) := ↥(homSubmodule M N)

/-- A Witt-linear equivalence respecting both operators. -/
def Isomorphic (M N : DieudonneModule p k) : Prop :=
  ∃ e : M.X ≃ₗ[W] N.X, M.Intertwines N e.toLinearMap

private def dualF (M : DieudonneModule p k) :
    Module.Dual W M.X →ₛₗ[(σ).toRingHom] Module.Dual W M.X where
  toFun f :=
    { toFun := fun x => σ (f (M.V x))
      map_add' := by
        intro x y
        rw [M.V.map_add, f.map_add, map_add]
      map_smul' := by
        intro a x
        rw [M.V.map_smulₛₗ, f.map_smul]
        change σ ((σ).symm a * f (M.V x)) = a * σ (f (M.V x))
        rw [map_mul, RingEquiv.apply_symm_apply] }
  map_add' := by
    intro f g
    apply LinearMap.ext
    intro x
    exact map_add σ (f (M.V x)) (g (M.V x))
  map_smul' := by
    intro a f
    apply LinearMap.ext
    intro x
    exact map_mul σ a (f (M.V x))

private def dualV (M : DieudonneModule p k) :
    Module.Dual W M.X →ₛₗ[(σ).symm.toRingHom] Module.Dual W M.X where
  toFun f :=
    { toFun := fun x => (σ).symm (f (M.F x))
      map_add' := by
        intro x y
        rw [M.F.map_add, f.map_add, map_add]
      map_smul' := by
        intro a x
        rw [M.F.map_smulₛₗ, f.map_smul]
        change (σ).symm (σ a * f (M.F x)) = a * (σ).symm (f (M.F x))
        rw [map_mul, RingEquiv.symm_apply_apply] }
  map_add' := by
    intro f g
    apply LinearMap.ext
    intro x
    exact map_add (σ).symm (f (M.F x)) (g (M.F x))
  map_smul' := by
    intro a f
    apply LinearMap.ext
    intro x
    exact map_mul (σ).symm a (f (M.F x))

/-- The Witt-linear dual has Frobenius adjoint to Verschiebung with twist `σ`,
and Verschiebung adjoint to Frobenius with twist `σ⁻¹`. -/
def dual (M : DieudonneModule p k) : DieudonneModule p k where
  X := Module.Dual W M.X
  F := dualF M
  V := dualV M
  FV := by
    intro f
    apply LinearMap.ext
    intro x
    change σ ((σ).symm (f (M.F (M.V x)))) = (p : W) • f x
    rw [RingEquiv.apply_symm_apply, M.FV, map_smul]
  VF := by
    intro f
    apply LinearMap.ext
    intro x
    change (σ).symm (σ (f (M.V (M.F x)))) = (p : W) • f x
    rw [RingEquiv.symm_apply_apply, M.VF, map_smul]

end DieudonneModule

end Langlands
