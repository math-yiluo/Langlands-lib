import Langlands.Stabilization.Descent.ParameterCoefficients

/-! # The endoscopic expansion at the identity parameter -/

noncomputable section
namespace Langlands.Stabilization.Descent

open Global StableParameters GeometricCoefficients Endoscopy.Weighted.OrbitalGerm
open scoped CategoryTheory.MonObj Classical

universe u

namespace DescentIdentity

variable {F : Type} [Field F] [NumberField F] {V : Finset (Place F)}

/-- Root and Weyl coordinates at the identity in an ordinary group. -/
structure Origin (C : Coordinates F) where
  p : Pair C
  e : C.E
  torus : C.present 1 e = p.mu
  fixed : ∀ w, C.act w p.mu = p.mu
  ordinary : ∀ α, ¬ C.typeThree α
  generate : Subgroup.closure (Set.range C.reflection) = ⊤

/-- Compatibility of the marking with the parameter of the identity point. -/
structure Mark {A : Input F V} (D : A.Parameters) extends Origin D.source where
  point : A.Point
  one : point.val = 1
  parameter : D.chi ⟨_, Set.mem_range_self point⟩ = p.classOf

/-- The markings at the source and at all terms of the endoscopic family. -/
structure Expansion (F : Type) [Field F] [NumberField F] (V : Finset (Place F)) where
  system : System.{u} F V
  params : system.Parameters
  i : system.I
  source : Mark (params.data i)
  lower : ∀ j, Mark (params.data (system.child i j).val)
  preserves : ∀ j, (params.norm i j).torus (lower j).p.mu = source.p.mu

namespace Expansion

variable (E : Expansion F V)

abbrev input := E.system.input E.i
abbrev family := E.system.family E.i

/-- Restore the maximal datum exactly in the quasi-split inner case. -/
abbrev Index := E.family.J ⊕ { _x : Unit // E.input.X.QuasiSplitInner }

def coefficient : E.Index → ℚ
  | .inl j => Coefficient.mwCoefficient (E.family.term j).globalData
  | .inr _ => 1

def transfer : E.Index → Dist E.input.ordinary
  | .inl j => (E.family.term j).transfer.dualMap
      ((E.system.input (E.system.child E.i j).val).lift.val.dualMap
        (E.params.SA (E.system.child E.i j) (E.lower j).p.classOf))
  | .inr h => E.params.SA ⟨E.i, h.property⟩ E.source.p.classOf

/-- The endoscopic and invariant coefficients at the same parameter. -/
def endoscopic : Dist E.input.ordinary := E.params.AE E.i E.source.p.classOf

def invariant : Dist E.input.ordinary := (E.params.data E.i).invariant E.source.p.classOf

end Expansion
end DescentIdentity

open DescentIdentity

/-- The identity fibre of VII.1.7 and its use in VII.8.2, before the
ordinary stabilization theorem is applied. -/
def DescentIdentityStatement : Prop :=
  ∀ {F : Type} [Field F] [NumberField F],
    (∀ (C D : Coordinates F) (x : Origin C) (y : Origin D) (f : Change C D),
      f.IsEndoscopic → f.torus x.p.mu = y.p.mu →
      C.central x.p.mu = ⊤ ∧ D.central y.p.mu = ⊤ ∧
      {z | f.onStab z = y.p.classOf} = {x.p.classOf}) ∧
    ∀ (V : Finset (Place F)) (E : Expansion.{u} F V),
      (∀ j, {z | (E.params.norm E.i j).onStab z = E.source.p.classOf} =
        {(E.lower j).p.classOf}) ∧
      E.endoscopic = ∑ j, (E.coefficient j : ℂ) • E.transfer j

end Langlands.Stabilization.Descent
