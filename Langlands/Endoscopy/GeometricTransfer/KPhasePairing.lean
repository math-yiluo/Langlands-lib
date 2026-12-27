import Langlands.Endoscopy.GeometricTransfer.KRealCoordinates
import Langlands.Endoscopy.GeometricTransfer.KRealCycles

/-! # Evaluation of dual cycles on two-term real complexes -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 900000
namespace Langlands.Endoscopy.GeometricTransfer.RealPhase
open Langlands.Weil.Archimedean Principal LocalDuality Weighted TwistedConjugacy StableOrbit
open SimultaneousTransfer RealCycles
local notation "Γ" => GaloisSide ℝ
local notation "σ" => conjugation
local notation "ω" => RealWeil.j

variable {U V M N : Type} [CommGroup U] [CommGroup V] [CommGroup M] [CommGroup N]

/-- Evaluations in opposite degrees. The actions on the character side include
inversion, since the phase of a conjugate is the inverse phase. -/
structure Evaluations (X : TorusComplex Γ U V) (Y : TorusComplex RealWeil N M) where
  left : U →* M →* ℂˣ
  right : V →* N →* ℂˣ
  conj_left : ∀ u m, left (X.act₀ σ u) m = left u (Y.act₁ ω m)
  conj_right : ∀ v n, right (X.act₁ σ v) n = right v (Y.act₀ ω n)
  adjoint : ∀ u n, right (X.d u) n = left u (Y.d n)

namespace Evaluations
variable {X : TorusComplex Γ U V} {Y : TorusComplex RealWeil N M} (E : Evaluations X Y)
local notation "P" => ((Γ → U) × V)
local notation "Q" => ((RealWeil → N) × M)

/-- Evaluate at conjugation and the odd Weil element. -/
def value (x : P) (y : Q) : ℂˣ := E.left (x.1 σ) y.2 / E.right x.2 (y.1 ω)

theorem mul_left (x x' : P) (y : Q) : E.value (x * x') y = E.value x y * E.value x' y := by
  simp only [value, Prod.fst_mul, Prod.snd_mul, Pi.mul_apply, map_mul, MonoidHom.mul_apply,
    div_mul_div_comm]

theorem mul_right (x : P) (y y' : Q) : E.value x (y * y') = E.value x y * E.value x y' := by
  simp only [value, Prod.fst_mul, Prod.snd_mul, Pi.mul_apply, map_mul, div_mul_div_comm]

theorem boundary_left (u : U) (y : Q) (hy : Y.IsCycle y) : E.value (X.boundary u) y = 1 := by
  apply div_eq_one.mpr
  change E.left (u⁻¹ * X.act₀ σ u) y.2 = E.right (X.d u) (y.1 ω)
  rw [E.adjoint, hy.2.2, map_mul, MonoidHom.mul_apply, map_inv, MonoidHom.inv_apply,
    E.conj_left, map_mul, map_inv]

theorem boundary_right (x : P) (n : N) (hx : X.IsCycle x) : E.value x (Y.boundary n) = 1 := by
  apply div_eq_one.mpr
  change E.left (x.1 σ) (Y.d n) = E.right x.2 (n⁻¹ * Y.act₀ ω n)
  rw [← E.adjoint, hx.2.2, map_mul, MonoidHom.mul_apply, map_inv, MonoidHom.inv_apply,
    E.conj_right, map_mul, map_inv]

def pairing : TorusComplex.Pairing X Y where
  pair := E.value
  mul_left x x' y _ _ _ _ := E.mul_left x x' y
  mul_right x y y' _ _ _ _ := E.mul_right x y y'
  change_left x y u _ hy _ := by rw [E.mul_left, E.boundary_left _ _ hy, mul_one]
  change_right x y n hx _ _ := by rw [E.mul_right, E.boundary_right _ _ hx, mul_one]

theorem natural {U' V' M' N' : Type} [CommGroup U'] [CommGroup V'] [CommGroup M'] [CommGroup N']
    {X' : TorusComplex Γ U' V'} {Y' : TorusComplex RealWeil N' M'}
    (F : Evaluations X' Y') (p : X.Map X') (i : Y'.Map Y)
    (hl : ∀ u m, E.left u (i.f₁ m) = F.left (p.f₀ u) m)
    (hr : ∀ v n, E.right v (i.f₀ n) = F.right (p.f₁ v) n) :
    TorusComplex.Natural p i E.pairing F.pairing := by
  intro x y _ _
  exact congrArg₂ (· / ·) (hl (x.1 σ) y.2) (hr x.2 (y.1 ω))

variable {A B : Type} [CommGroup A] [MulDistribMulAction Γ A] [CommGroup B]
  (j : KernelTorusMap A X) (y : (RealWeil → N) × M)

/-- A dual cycle read against a centralizer embedded in the kernel. -/
def variation (hy : Y.IsCycle y) : Variation A :=
  ⟨⟨U, V, N, M, X, Y, E.pairing⟩, j, y, hy⟩

theorem character (hy : Y.IsCycle y) (D : Coordinates σ A B) (b : D.anti)
    (hb : ∀ a, E.left (j.incl a) y.2 = Circle.toUnits (phase (D.eval a b.val))) :
    (E.variation j y hy).character = D.character b := by
  apply MonoidHom.ext
  intro c
  obtain ⟨z, hz, he⟩ := c.property
  rw [show c = lcClass z hz from Subtype.ext he.symm]
  change j.character E.pairing hy (lcClass z hz) = D.character b (lcClass z hz)
  rw [j.character_class, D.character_class]
  change E.left (j.incl (z.val σ)) y.2 / E.right 1 (y.1 ω) = _
  rw [map_one, MonoidHom.one_apply, div_one, hb]

end Evaluations
end Langlands.Endoscopy.GeometricTransfer.RealPhase
