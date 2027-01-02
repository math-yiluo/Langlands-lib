import Langlands.Ngo.OrdinaryTransverse

/-! # Equality of neutral integral subgroups at exponent zero -/

noncomputable section
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry Langlands.GroupScheme
open scoped CategoryTheory.MonObj ValuativeRel

namespace Langlands.Ngo
universe u i y
attribute [local instance] OrdinaryPair.baseField OrdinaryPair.field OrdinaryPair.valuation
  OrdinaryPair.topology OrdinaryPair.localField OrdinaryPair.algebra

/-- At exponent zero the matching isomorphism extends to the neutral models
and transports their integral subgroups over every valued extension. -/
def OrdinaryNeutralEqualityStatement : Prop :=
  ∀ P : OrdinaryPair.{u,i,y}, P.exponent = 0 →
  ∀ M N, P.ambient.IsNeutralModel (P.section₀ ≫ P.ν) P.generic_transfer M →
    P.endoscopic.IsNeutralModel P.section₀ P.generic N →
    ∀ f : P.J.group.toGrp ≅ P.K.group.toGrp, Cameral.MatchesTori P.framed P.J P.K f.hom →
      (∃ ψ : M.Hom N f.hom, IsIso ψ.hom) ∧
      ∀ (L : Type u) [Field L] [ValuativeRel L] [Algebra P.F L] [ValuativeExtension P.F L],
        (M.baseChangeValued L).integralPoints =
          (N.baseChangeValued L).integralPoints.comap
            (rationalPoints.map ((baseChange (Spec.algebraMap P.F L)).map f.hom))

end Langlands.Ngo
