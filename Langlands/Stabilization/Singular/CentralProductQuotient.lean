import Langlands.TraceFormula.TwistedOrbitalProduct
import Langlands.BaseChange.OrbitalIntegral

/-! # Orbital quotient measure for a product with a central point -/

noncomputable section

namespace Langlands.Stabilization.Singular

open MeasureTheory BaseChange TraceFormula QuotientIntegration

attribute [local instance high] leftQuotientMeasurableSpace
attribute [local instance] leftQuotient_borelSpace

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false

/-- Push the product of the first orbital quotient measure and the mass at the identity
coset to the product orbital quotient. For central `y` this second quotient is a point. -/
def centralProductQuotient {G H : Type*} [Group G] [Group H]
    [TopologicalSpace G] [TopologicalSpace H] [IsTopologicalGroup G] [IsTopologicalGroup H]
    (x : G) (y : H) (ν : Measure (LeftQuotient (twistedCentralizer (MonoidHom.id G) x))) :
    Measure (LeftQuotient (twistedCentralizer (MonoidHom.id (G × H)) (x, y))) :=
  twistedOrbitProductMeasure (ContinuousMulEquiv.refl (G × H))
    (MonoidHom.id G) (MonoidHom.id H) (MonoidHom.id (G × H)) (fun _ => rfl) (x, y) ν
    (Measure.dirac (Quotient.mk _ 1))

end Langlands.Stabilization.Singular
