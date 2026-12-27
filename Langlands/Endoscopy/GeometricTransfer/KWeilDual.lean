import Langlands.Endoscopy.GeometricTransfer.KLogForms
import Mathlib.Analysis.Complex.Convex

/-! # The complex dual tori of a real character presentation -/

noncomputable section
set_option autoImplicit false
namespace Langlands.Endoscopy.GeometricTransfer.RealPhase
open Langlands.Weil.Archimedean Principal SimultaneousTransfer

/-- Complex points with the integral dual of `M` as character group. -/
abbrev ComplexDual (M : Type) [CommGroup M] := ZForm M →* ℂˣ

variable {M N : Type} [CommGroup M] [CommGroup N]

/-- Covariant action on the complex points in cocharacter coordinates. -/
def dualMap (p : M →* N) : ComplexDual M →* ComplexDual N :=
  MonoidHom.mk' (fun u => u.comp (MonoidHom.mk' (fun q : ZForm N => q.comp p)
    (fun _ _ => rfl))) (fun _ _ => rfl)

theorem dualMap_apply (p : M →* N) (u : ComplexDual M) (q : ZForm N) :
    dualMap p u q = u (q.comp p) := rfl

/-- Evaluate a cocharacter of the dual torus at minus one. -/
def minusOne : M →* ComplexDual M := MonoidHom.mk' (fun m => MonoidHom.mk'
  (fun q : ZForm M => (-1 : ℂˣ) ^ (q m).toAdd) (by
    intro q t; rw [MonoidHom.mul_apply, toAdd_mul, zpow_add])) (by
  intro m n; apply MonoidHom.ext; intro q
  change (-1 : ℂˣ) ^ (q (m * n)).toAdd = (-1 : ℂˣ) ^ (q m).toAdd * (-1 : ℂˣ) ^ (q n).toAdd
  rw [map_mul, toAdd_mul, zpow_add])

theorem minusOne_inv (m : M) : minusOne m⁻¹ = minusOne m := by
  apply MonoidHom.ext; intro q
  change (-1 : ℂˣ) ^ (q m⁻¹).toAdd = (-1 : ℂˣ) ^ (q m).toAdd
  rw [map_inv, toAdd_inv, zpow_neg, ← inv_zpow, inv_neg, inv_one]

namespace Characters
variable (C : Characters M)

set_option backward.isDefEq.respectTransparency false in
private def opposite : Characters (ComplexDual M) where
  τ := (dualMap C.τ)⁻¹
  involutive u := by
    change (dualMap C.τ (dualMap C.τ u)⁻¹)⁻¹ = u
    erw [map_inv (dualMap C.τ), inv_inv]
    apply MonoidHom.ext; intro q
    rw [dualMap_apply, dualMap_apply]
    exact congrArg u (MonoidHom.ext fun x => congrArg q (C.involutive x))

/-- Ordinary Weil action on the dual torus through the involution on cocharacters. -/
def dualAction : RealWeil →* MulAut (ComplexDual M) := C.opposite.twist

theorem dualAction_j (u : ComplexDual M) : C.dualAction RealWeil.j u = dualMap C.τ u := by
  rw [dualAction, twist_apply]
  exact inv_inv (dualMap C.τ u)

private theorem twist_eq {w v : RealWeil} (h : MW.realWeilProjection w = MW.realWeilProjection v) :
    C.twist w = C.twist v := by
  change MW.realWeilProjection.toMonoidHom w = MW.realWeilProjection.toMonoidHom v at h
  simp only [twist, MonoidHom.comp_apply, h]

private theorem weil_cases (w : RealWeil) :
    MW.realWeilProjection w = MW.realWeilProjection 1 ∨
    MW.realWeilProjection w = MW.realWeilProjection RealWeil.j := by
  rw [map_one, ← conjugation_eq]
  exact galois_cases _

theorem minusOne_twist (w : RealWeil) (m : M) :
    minusOne (C.twist w m) = C.dualAction w (minusOne m) := by
  rcases weil_cases w with h | h
  · rw [C.twist_eq h, dualAction, C.opposite.twist_eq h, map_one, map_one]; rfl
  rw [C.twist_eq h, twist_apply, minusOne_inv, dualAction, C.opposite.twist_eq h,
    ← dualAction, dualAction_j]
  rfl

theorem dualAction_map (F : Characters N) (p : M →* N) (h : ∀ x, p (C.τ x) = F.τ (p x))
    (w : RealWeil) (u : ComplexDual M) : dualMap p (C.dualAction w u) = F.dualAction w (dualMap p u) := by
  rcases weil_cases w with e | e
  · rw [dualAction, dualAction, C.opposite.twist_eq e, F.opposite.twist_eq e, map_one, map_one]; rfl
  rw [dualAction, dualAction, C.opposite.twist_eq e, F.opposite.twist_eq e,
    ← dualAction, ← dualAction, dualAction_j, dualAction_j]
  apply MonoidHom.ext; intro q
  simp only [dualMap_apply]
  exact congrArg u (MonoidHom.ext fun m => congrArg q (h m))

end Characters

namespace Presentation
local notation "Γ" => GaloisSide ℝ
local notation "ω" => RealWeil.j
variable {A B : Type} [CommGroup A] [MulDistribMulAction Γ A] [CommGroup B]
  {D : Coordinates conjugation A B} (P : Presentation D M)

/-- Locally constant Weil cochains in the two complex dual tori. -/
def weilDual : TorusComplex RealWeil (ComplexDual P.r.ker) (ComplexDual M) where
  act₀ := P.relations.dualAction
  act₁ := P.source.dualAction
  d := dualMap P.r.ker.subtype
  equivariant := P.relations.dualAction_map P.source _ P.relation_eq
  regular := IsLocallyConstant

def halfMap : P.dual.Map P.weilDual where
  f₀ := minusOne
  f₁ := minusOne
  eq₀ := P.relations.minusOne_twist
  eq₁ := P.source.minusOne_twist
  comm _ := rfl
  regular _ h := IsLocallyConstant.comp h _

abbrev WeilInput := (RealWeil → ComplexDual P.r.ker) × ComplexDual M
variable {P} {y : P.WeilInput}

theorem weil_norm (hy : P.weilDual.IsCycle y) (h : ZForm P.r.ker) :
    y.1 ω h * y.1 ω (h.comp P.relations.τ) = 1 := by
  have h1 : y.1 1 = 1 := by
    have e := hy.2.1 1 1
    rw [one_mul, map_one, MulAut.one_apply] at e
    exact mul_left_cancel (e.symm.trans (mul_one (y.1 1)).symm)
  have hc : IsLocallyConstant y.1 := hy.1
  have e := (hc.comp_continuous RealWeil.ofComplex.continuous).apply_eq_of_preconnectedSpace (-1) 1
  change y.1 (RealWeil.ofComplex (-1)) = y.1 (RealWeil.ofComplex 1) at e
  rw [map_one, h1, ← RealWeil.j_sq, hy.2.1] at e
  change y.1 ω * P.relations.dualAction ω (y.1 ω) = 1 at e
  rw [Characters.dualAction_j] at e
  exact DFunLike.congr_fun e h

theorem weil_differential (hy : P.weilDual.IsCycle y) (k : ZForm M) :
    y.1 ω (k.comp P.r.ker.subtype) = (y.2 k)⁻¹ * y.2 (k.comp P.source.τ) := by
  have e := hy.2.2 ω
  change dualMap P.r.ker.subtype (y.1 ω) = y.2⁻¹ * P.source.dualAction ω y.2 at e
  rw [Characters.dualAction_j] at e
  exact DFunLike.congr_fun e k

end Presentation
end Langlands.Endoscopy.GeometricTransfer.RealPhase
