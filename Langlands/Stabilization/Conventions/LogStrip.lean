import Langlands.Stabilization.Elliptic.AdelicVolume
import Langlands.Stabilization.TwistedElliptic.ConnectedTamagawa

/-! # The logarithmic strip and norm-one quotient normalizations -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.Conventions

open Global Global.AdelicGroupPoints GroupScheme Elliptic TwistedElliptic

/-- Recover the norm-one measure of the rational quotient by restricting the
    full quotient to a measurable region in integral character coordinates. -/
def LogStripStatement : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (G : GroupScheme (Spec (CommRingCat.of F))),
    IsConnectedReductive G → ∀ (m : AdelicVolume F G),
    Nat.card (characterTorsion G) = 1 ∧ IsCharacterBasis m.basis ∧
    (∀ (D : Set (AdelicGroupPoints F G)), IsFundamentalDomain (rationalSubgroup F G) D m.full →
      (∀ (E : Set (Fin m.rank → ℝ)), MeasurableSet E →
        m.full (D ∩ ((fun g i => dualEval F G (m.basis i) (characterLog F G g)) ⁻¹' E)) =
          volume E * m.quotient Set.univ) ∧
      m.full (D ∩ logStrip m.basis) = m.quotient Set.univ) ∧
    (∀ t : ℝ, IsCovolume m.full t → m.covolume = t) ∧
    (IsConnectedTamagawa m.full → IsFiniteMeasure m.quotient ∧ 0 < m.covolume ∧
      ∃ hG : IsConnectedReductive G, HasConnectedOrder hG m.covolume)

end Langlands.Stabilization.Conventions
