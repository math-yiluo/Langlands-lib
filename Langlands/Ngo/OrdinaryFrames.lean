import Langlands.Ngo.Ordinary

/-! # Changes of endoscopic frame on the ordinary cameral fibre -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000
open CategoryTheory AlgebraicGeometry Langlands.GroupScheme
open scoped CategoryTheory.MonObj ValuativeRel

namespace Langlands.Ngo
open ToralTwist Nonstandard Nonstandard.ReductiveLieOrbit
universe u i y

attribute [local instance] OrdinaryPair.field OrdinaryPair.valuation OrdinaryPair.baseField
  OrdinaryPair.topology OrdinaryPair.localField OrdinaryPair.algebra fieldL algebraL finite_weylGroup

/-- Transferred frames exist and lie in one orbit under the stabilizer of κ.
The Galois translates also belong to this orbit. -/
def OrdinaryFramesStatement : Prop :=
  ∀ P : OrdinaryPair.{u,i,y}, Nonempty P.Lift ∧
    (∀ p p' : P.Lift, ∃ q ∈ kappaStabilizer P.D P.d.κ,
      (P.ambientFrame p).outer.move q = (P.ambientFrame p').outer) ∧
    ∀ (p : P.Lift) (σ : Gal(P.s.L/P.F)),
      let m := CameralTorus.fieldMap σ
      let g := (Over.map (Spec.algebraMap ↥𝒪[P.F] P.F)).map m
      let a := P.ambientFrame p
      ∃ q ∈ kappaStabilizer P.D P.d.κ,
        P.ρ.F.map g.op a.outer.s = P.ρ.act a.outer.s (LocallyConstant.const _ q.right) ∧
        g ≫ a.lift = (P.W.moveLift a.outer.s a.toLift q).val

end Langlands.Ngo
