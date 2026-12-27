import Langlands.Endoscopy.GeometricTransfer.KArrowPairing

/-! # Naturality of the real pairing for maps of torus complexes -/

noncomputable section
set_option autoImplicit false
namespace Langlands.Endoscopy.GeometricTransfer.RealPhase.Arrow
open Langlands.Weil.Archimedean Principal SimultaneousTransfer
local notation "ω" => RealWeil.j
variable {M N M' N' : Type} [CommGroup M] [CommGroup N] [CommGroup M'] [CommGroup N']
  {P : Arrow M N} {Q : Arrow M' N'}

/-- A square from `P` to `Q` on tori, written on their character groups. -/
structure Square (P : Arrow M N) (Q : Arrow M' N') where
  a : M' →* M
  b : N' →* N
  source : ∀ m, a (Q.source.τ m) = P.source.τ (a m)
  target : ∀ n, b (Q.target.τ n) = P.target.τ (b n)
  comm : ∀ n, P.p (b n) = a (Q.p n)

namespace Square
variable (S : Square P Q)

def geometric : P.geometric.Map Q.geometric where
  f₀ := MonoidHom.mk' (fun x => x.comp S.a) (fun _ _ => rfl)
  f₁ := MonoidHom.mk' (fun x => x.comp S.b) (fun _ _ => rfl)
  eq₀ := Q.source.points_comp P.source S.a S.source
  eq₁ := Q.target.points_comp P.target S.b S.target
  comm x := MonoidHom.ext fun n => congrArg x (S.comm n)
  regular _ h := IsLocallyConstant.comp h _

def dual : Q.dual.Map P.dual where
  f₀ := dualMap S.b
  f₁ := dualMap S.a
  eq₀ := Q.target.dualAction_map P.target S.b S.target
  eq₁ := Q.source.dualAction_map P.source S.a S.source
  comm u := MonoidHom.ext fun l => congrArg u (MonoidHom.ext fun n => congrArg l (S.comm n).symm)
  regular _ h q := h (q.comp S.b)

variable {x : X M N} {y : Y M' N'}

def logs (s : P.Logs x) : Q.Logs (S.geometric.push x) where
  f := s.f.comp S.a
  g := s.g.comp S.b
  l := s.l.comp S.a
  t := s.t.comp S.b
  hf m := s.hf (S.a m)
  hg n := s.hg (S.b n)
  hl m := by
    rw [integral_comp, MonoidHom.comp_apply, s.hl]
    simp only [MonoidHom.comp_apply, S.source]
  ht n := by
    rw [integral_comp, MonoidHom.comp_apply, s.ht]
    simp only [MonoidHom.comp_apply, S.target, S.comm]

variable [Module.Free ℤ (Additive N)] [Module.Finite ℤ (Additive N)]
  [Module.Free ℤ (Additive N')] [Module.Finite ℤ (Additive N')]

theorem eval (s : P.Logs x) (hy : Q.dual.IsCycle y) :
    s.eval (S.dual.cycle hy) = (S.logs s).eval hy := by
  change y.2 (s.l.comp S.a) * y.1 ω (s.t.comp S.b) *
    contract ((dualMap S.b).comp (restrict hy)) s.v =
    y.2 (s.l.comp S.a) * y.1 ω (s.t.comp S.b) * contract (restrict hy) (s.v.comp S.b)
  rw [contract_comp]

variable [Module.Free ℤ (Additive M)] [Module.Finite ℤ (Additive M)]
  [Module.Free ℤ (Additive M')] [Module.Finite ℤ (Additive M')]

theorem natural : TorusComplex.Natural S.geometric S.dual P.pairing Q.pairing := by
  intro x y hx hy
  obtain ⟨s⟩ := logs_nonempty hx
  change P.value _ _ = Q.value _ _
  rw [P.value_eq s hx (S.dual.cycle hy), Q.value_eq (S.logs s) (S.geometric.cycle hx) hy]
  exact S.eval s hy

end Square
end Langlands.Endoscopy.GeometricTransfer.RealPhase.Arrow
