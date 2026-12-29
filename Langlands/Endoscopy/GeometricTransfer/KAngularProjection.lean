import Langlands.Endoscopy.GeometricTransfer.KAngularCocycle
import Langlands.Endoscopy.GeometricTransfer.KEnclosingDifference
import Langlands.Endoscopy.GeometricTransfer.KCoverDual

/-! # Projection of angular cocycles to sign cycles -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace Langlands.Endoscopy.GeometricTransfer.RealPhase
open Langlands.Weil.Archimedean SimultaneousTransfer
local notation "Γ" => GaloisSide ℝ
local notation "ω" => RealWeil.j
local notation "ι" => RealWeil.ofComplex
variable {A B L M : Type} [CommGroup A] [MulDistribMulAction Γ A]
  [CommGroup B] [CommGroup L] [CommGroup M] {D : Coordinates conjugation A B}
  {P : Presentation D L}

namespace Presentation.Difference
open LiftMap
variable (X : P.Difference) (F : P.LiftMap M) (d : D.anti) (t : L) (ht : P.r t = d.val)

/-- A lift through the difference of the norm of a lift through the presentation. -/
def exponent (ht : P.r t = d.val) : L := (X.onto (normRelation d t ht)).choose

theorem exponent_eq : X.q (X.exponent d t ht) = normRelation d t ht :=
  (X.onto (normRelation d t ht)).choose_spec

theorem fixed_exponent : X.q (P.source.τ (X.exponent d t ht)) = X.q (X.exponent d t ht) := by
  rw [X.equivariant, exponent_eq]
  apply Subtype.ext
  change P.source.τ (t * P.source.τ t) = t * P.source.τ t
  rw [map_mul, P.source.involutive, mul_comm]

/-- Change of the dual torus cochain and of the dual torus point before passing to the cover. -/
def variation (ht : P.r t = d.val) : Arrow.Y L L :=
  (P.source.weilLift (X.exponent d t ht), minusOne t)

/-- Project the cochain along the twisting difference and the point to the dual of the cover. -/
def project : Arrow.Y L L →* Arrow.Y M P.r.ker := MonoidHom.mk'
  (fun b => (fun w => dualMap X.q (b.1 w), dualMap F.a b.2)) (by
    intro b c
    exact Prod.ext (funext fun w => map_mul (dualMap X.q) (b.1 w) (c.1 w))
      (map_mul (dualMap F.a) b.2 c.2))

theorem project_complex (z : ℂˣ) : dualMap X.q ((X.variation d t ht).1 (ι z)) = 1 := by
  change dualMap X.q (P.source.weilLift (X.exponent d t ht) (ι z)) = 1
  rw [Characters.weilLift_complex, Characters.angularDifference, MonoidHom.div_apply,
    map_div, angularPoint_map, angularPoint_map, X.fixed_exponent]
  exact div_eq_one.mpr rfl

theorem project_j : dualMap X.q ((X.variation d t ht).1 ω) = minusOne (normRelation d t ht) := by
  change dualMap X.q (P.source.weilLift (X.exponent d t ht) ω) = _
  rw [Characters.weilLift_j, ← X.exponent_eq d t ht]
  rfl

theorem project_variation : X.project F (X.variation d t ht) = F.signCycle d t ht := by
  refine Prod.ext (funext fun w => ?_) rfl
  change dualMap X.q ((X.variation d t ht).1 w) = (F.signCycle d t ht).1 w
  obtain ⟨z, rfl | rfl⟩ := weil_cases w
  · rw [X.project_complex, F.signCycle_complex]
  have hc : (X.variation d t ht).1 (ι z * ω) =
      (X.variation d t ht).1 (ι z) * (X.variation d t ht).1 ω := by
    exact (P.source.weilLift_cocycle (X.exponent d t ht) (ι z) ω).trans (by
      rw [Characters.dualAction_complex]; rfl)
  have hs := (F.signCycle_cycle d t ht).2.1 (ι z) ω
  rw [hc, map_mul, X.project_complex, X.project_j, hs, F.signCycle_complex, F.signCycle_j]
  change 1 * _ = 1 * P.relations.dualAction (ι z) _
  rw [Characters.dualAction_complex]; rfl

/-- Twisting a dual torus cochain by the angular lift realizes division by the sign cycle. -/
theorem project_div (b : Arrow.Y L L) : X.project F (b / X.variation d t ht) =
    X.project F b / F.signCycle d t ht := by
  erw [map_div (X.project F) b (X.variation d t ht), X.project_variation]

private theorem difference_map (a : L →* L) (ha : ∀ l, (X.q l).val = l / a l) (u : ComplexDual L) :
    dualMap P.r.ker.subtype (dualMap X.q u) = u / dualMap a u := by
  apply MonoidHom.ext
  intro q
  change u ((q.comp P.r.ker.subtype).comp X.q) = u q / u (q.comp a)
  rw [← map_div]
  apply congrArg u
  apply MonoidHom.ext
  intro l
  change q (X.q l).val = q l / q (a l)
  rw [ha, map_div]

/-- Compatibility keeping the twisting cocycle fixed when the Weil section
and the twisted semisimple element are multiplied by the two components. -/
theorem intertwines (a : L →* L) (ha : ∀ l, (X.q l).val = l / a l) (w : RealWeil) :
    minusOne t * dualMap a ((X.variation d t ht).1 w) =
      (X.variation d t ht).1 w * P.source.dualAction w (minusOne t) := by
  have h : dualMap X.q ((X.variation d t ht).1 w) = (P.halfMap.push (P.lift d t ht)).1 w := by
    let F' : P.LiftMap L := ⟨P.source, MonoidHom.id _, fun _ => rfl⟩
    exact congrFun (congrArg Prod.fst (X.project_variation F' d t ht)) w
  have hc := (P.halfMap.cycle (P.cycle d t ht)).2.2 w
  change dualMap P.r.ker.subtype ((P.halfMap.push (P.lift d t ht)).1 w) =
    (minusOne t)⁻¹ * P.source.dualAction w (minusOne t) at hc
  rw [← h, X.difference_map a ha] at hc
  have hs : (minusOne t)⁻¹ = minusOne t := (map_inv minusOne t).symm.trans (minusOne_inv _)
  have he : (P.source.dualAction w (minusOne t))⁻¹ = P.source.dualAction w (minusOne t) :=
    (map_inv (P.source.dualAction w) _).symm.trans (congrArg _ hs)
  erw [hs, ← he, ← div_eq_mul_inv (minusOne t) (P.source.dualAction w (minusOne t))] at hc
  erw [div_eq_div_iff_mul_eq_mul (a := (X.variation d t ht).1 w)] at hc
  exact hc.symm

end Presentation.Difference
end Langlands.Endoscopy.GeometricTransfer.RealPhase
