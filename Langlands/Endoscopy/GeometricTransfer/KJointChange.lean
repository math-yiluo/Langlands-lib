import Langlands.Endoscopy.GeometricTransfer.KPresentationSquare

/-! # Changing the joint term on real torus complexes -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace Langlands.Endoscopy.GeometricTransfer.RealPhase.Arrow
open Langlands.Weil.Archimedean Principal SimultaneousTransfer RealCycles LocalDuality Weighted TwistedConjugacy StableOrbit
local notation "Γ" => GaloisSide ℝ
variable {M N M' N' : Type} [CommGroup M] [CommGroup N] [CommGroup M'] [CommGroup N']
  {Q : Arrow M N} {R : Arrow M' N'}

theorem dual_div {y z : Y M N} (hy : Q.dual.IsCycle y) (hz : Q.dual.IsCycle z) :
    Q.dual.IsCycle (y / z) := by
  refine ⟨fun q => (hy.1 q).div' (hz.1 q), fun g h => ?_, fun g => ?_⟩
  · change y.1 (g * h) / z.1 (g * h) = y.1 g / z.1 g * Q.dual.act₀ g (y.1 h / z.1 h)
    erw [hy.2.1, hz.2.1, map_div (Q.dual.act₀ g), div_mul_div_comm]
  · change Q.dual.d (y.1 g / z.1 g) = (y.2 / z.2)⁻¹ * Q.dual.act₁ g (y.2 / z.2)
    erw [map_div Q.dual.d, hy.2.2, hz.2.2, map_div (Q.dual.act₁ g), ← div_mul_div_comm,
      inv_div, inv_div_inv]

theorem push_one {G H : Type} [CommGroup G] [CommGroup H]
    {W : Type} [Group W] (C : TorusComplex W G H) (x : (W → G) × H) :
    x = x * C.boundary 1 := by
  have h : C.boundary 1 = 1 := by
    apply Prod.ext
    · funext w
      change (1 : G)⁻¹ * C.act₀ w 1 = 1
      rw [inv_one, map_one, one_mul]
    exact map_one C.d
  rw [h, mul_one]

/-- Geometric and Weil cycles to be paired in the joint term. -/
structure Joint (Q : Arrow M N) where
  x : X M N
  y : Y M N
  hx : Q.geometric.IsCycle x
  hy : Q.dual.IsCycle y

namespace Joint
variable [Module.Free ℤ (Additive M)] [Module.Finite ℤ (Additive M)]
  [Module.Free ℤ (Additive N)] [Module.Finite ℤ (Additive N)]

def term (b : Q.Joint) : RealCycles.Term :=
  ⟨⟨_, _, _, _, Q.geometric, Q.dual, Q.pairing⟩, b.x, b.y, b.hx, b.hy⟩

variable {A B L : Type} [CommGroup A] [MulDistribMulAction Γ A] [CommGroup B] [CommGroup L]
  {D : Coordinates conjugation A B} (P : Presentation D L) (d : D.anti) (m : L) (hm : P.r m = d.val)
  (S : Q.Square R) (T : Q.Square P.arrow) (b : R.Joint) {x : X M N} (hx : Q.geometric.IsCycle x)

/-- Pull back the old Weil cycle and divide by the image of the variation at minus one. -/
def change (hm : P.r m = d.val) (hx : Q.geometric.IsCycle x) : Q.Joint :=
  ⟨x, S.dual.push b.y / (P.pull T).push (P.halfMap.push (P.lift d m hm)), hx,
    dual_div (S.dual.cycle b.hy) ((P.pull T).cycle (P.halfMap.cycle (P.cycle d m hm)))⟩

variable [Module.Free ℤ (Additive M')] [Module.Finite ℤ (Additive M')]
  [Module.Free ℤ (Additive N')] [Module.Finite ℤ (Additive N')]
  [Module.Free ℤ (Additive L)] [Module.Finite ℤ (Additive L)]
  [Module.Free ℤ (Additive P.r.ker)] [Module.Finite ℤ (Additive P.r.ker)]
  {c : Cocycle Γ A}

theorem relates (hs : ∃ u, S.geometric.push x = b.x * R.geometric.boundary u)
    (ht : ∃ v, T.geometric.push x = P.inclusion.push c * P.geometric.boundary v) :
    (P.weilVariation d m hm).Relates (change P d m S T b hm hx).term b.term c := by
  let z := (P.pull T).push (P.halfMap.push (P.lift d m hm))
  refine ⟨S.geometric, S.dual, T.geometric, P.pull T, S.natural, P.natural T, hs, ht, ?_, 1, ?_⟩
  · change Q.dual.IsCycle (S.dual.push b.y / z * z)
    erw [div_mul_cancel (S.dual.push b.y) z]
    exact S.dual.cycle b.hy
  · exact (div_mul_cancel (S.dual.push b.y) z).trans (push_one Q.dual _)

theorem value_change (hc : IsLocallyConstant c.val)
    (hs : ∃ u, S.geometric.push x = b.x * R.geometric.boundary u)
    (ht : ∃ v, T.geometric.push x = P.inclusion.push c * P.geometric.boundary v) :
    (change P d m S T b hm hx).term.value * D.character d (lcClass c hc) = b.term.value := by
  rw [← P.weil_character d m hm]
  exact RealCycles.Variation.Relates.value (D := P.weilVariation d m hm) (c := c)
    (relates P d m hm S T b hx hs ht) hc

end Joint
end Langlands.Endoscopy.GeometricTransfer.RealPhase.Arrow
