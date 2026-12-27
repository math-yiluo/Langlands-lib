import Langlands.Endoscopy.GeometricTransfer.KContraction

/-! # A two-term real torus complex and the restriction of a Weil cycle -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace Langlands.Endoscopy.GeometricTransfer.RealPhase
open Langlands.Weil.Archimedean Principal SimultaneousTransfer
local notation "Γ" => GaloisSide ℝ
local notation "ω" => RealWeil.j
local notation "ι" => RealWeil.ofComplex

variable {M N : Type} [CommGroup M] [CommGroup N]

theorem Characters.dualAction_complex (C : Characters M) (z : ℂˣ) :
    C.dualAction (ι z) = 1 := by
  rw [← map_one C.dualAction]
  rfl

/-- A map of character groups in the direction opposite to the geometric differential. -/
structure Arrow (M N : Type) [CommGroup M] [CommGroup N] where
  source : Characters M
  target : Characters N
  p : N →* M
  equivariant : ∀ n, p (target.τ n) = source.τ (p n)

namespace Arrow
variable (T : Arrow M N)

def geometric : TorusComplex Γ (M →* ℂˣ) (N →* ℂˣ) where
  act₀ := T.source.points
  act₁ := T.target.points
  d := MonoidHom.mk' (fun a => a.comp T.p) (fun _ _ => rfl)
  equivariant := T.target.points_comp T.source _ T.equivariant
  regular := IsLocallyConstant

/-- On the Weil side require continuity after evaluation on each integral form. -/
def dual : TorusComplex RealWeil (ComplexDual N) (ComplexDual M) where
  act₀ := T.target.dualAction
  act₁ := T.source.dualAction
  d := dualMap T.p
  equivariant := T.target.dualAction_map T.source _ T.equivariant
  regular c := ∀ q : ZForm N, Continuous fun w => c w q

abbrev X (M N : Type) [CommGroup M] [CommGroup N] := (Γ → M →* ℂˣ) × (N →* ℂˣ)
abbrev Y (M N : Type) [CommGroup M] [CommGroup N] := (RealWeil → ComplexDual N) × ComplexDual M

variable {T} {y z : Y M N}

/-- The restriction is a homomorphism since the Weil action factors through parity. -/
def restrict (hy : T.dual.IsCycle y) : ℂˣ →* ComplexDual N :=
  MonoidHom.mk' (fun a => y.1 (ι a)) (by
    intro a b
    rw [map_mul, hy.2.1]
    change _ * T.target.dualAction (ι a) _ = _
    rw [Characters.dualAction_complex, MulAut.one_apply])

theorem restrict_mul (hy : T.dual.IsCycle y) (hz : T.dual.IsCycle z)
    (h : T.dual.IsCycle (y * z)) : restrict h = restrict hy * restrict hz := rfl

theorem restrict_boundary (hy : T.dual.IsCycle y) (u : ComplexDual N)
    (h : T.dual.IsCycle (y * T.dual.boundary u)) : restrict h = restrict hy := by
  apply MonoidHom.ext
  intro a
  change y.1 (ι a) * (u⁻¹ * T.target.dualAction (ι a) u) = _
  erw [Characters.dualAction_complex, MulAut.one_apply, inv_mul_cancel u, mul_one]
  rfl

theorem killed (hy : T.dual.IsCycle y) : (dualMap T.p).comp (restrict hy) = 1 := by
  apply MonoidHom.ext
  intro a
  have e := hy.2.2 (ι a)
  change dualMap T.p (y.1 (ι a)) = y.2⁻¹ * T.source.dualAction (ι a) y.2 at e
  erw [Characters.dualAction_complex, MulAut.one_apply, inv_mul_cancel y.2] at e
  exact e

theorem norm (hy : T.dual.IsCycle y) (q : ZForm N) :
    y.1 ω q * y.1 ω (q.comp T.target.τ) = restrict hy (-1) q := by
  have e := hy.2.1 ω ω
  change y.1 (ω * ω) = y.1 ω * T.target.dualAction ω (y.1 ω) at e
  rw [RealWeil.j_sq, Characters.dualAction_j] at e
  exact DFunLike.congr_fun e.symm q

theorem differential (hy : T.dual.IsCycle y) (k : ZForm M) :
    y.1 ω (k.comp T.p) = (y.2 k)⁻¹ * y.2 (k.comp T.source.τ) := by
  have e := hy.2.2 ω
  change dualMap T.p (y.1 ω) = y.2⁻¹ * T.source.dualAction ω y.2 at e
  rw [Characters.dualAction_j] at e
  exact DFunLike.congr_fun e k

theorem contract_restriction [Module.Free ℤ (Additive M)] [Module.Finite ℤ (Additive M)]
    [Module.Free ℤ (Additive N)] [Module.Finite ℤ (Additive N)]
    (hy : T.dual.IsCycle y) (a : M →* ℂˣ) : contract (restrict hy) (a.comp T.p) = 1 := by
  rw [contract_comp, killed hy, contract_one]

end Arrow
end Langlands.Endoscopy.GeometricTransfer.RealPhase
