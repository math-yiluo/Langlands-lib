import Langlands.GroupScheme.Descent.InvariantIdealTransport
import Langlands.GroupScheme.Descent.FpqcPolarizedGroupSchemeEffectivity
import Langlands.AlgebraicGeometry.Picard.RelativeEffectiveDivisor
import Langlands.AlgebraicGeometry.Picard.EquivariantLineBundleDual

/-! # Equivariant line bundles of invariant effective Cartier divisors -/

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open Langlands.AlgebraicGeometry.Picard
open Langlands.Scheme.Modules Langlands.Scheme.Modules.LineBundleFlatDescent

set_option backward.isDefEq.respectTransparency false

namespace Langlands.GroupScheme.Descent.Datum

variable {B S : Scheme.{u}} {p : S ⟶ B} {G : GroupScheme S} (D : Datum p G) [Flat p]
  (Z : EffectiveCartierDivisor G.X.left) (hZ : Z.ideal.comap D.source = Z.ideal.comap D.target)

private def idealLineBundleTransport {T : Scheme.{u}} (a b : T ⟶ G.X.left)
    (h : D.schemeEquivalenceRelation.Related a b) :
    (LineBundle.pullback a).obj Z.idealLineBundle ≅ (LineBundle.pullback b).obj Z.idealLineBundle :=
  ObjectProperty.isoMk _
    (D.idealTransportAlongArrow Z.ideal hZ h.choose h.choose_spec.1 h.choose_spec.2)

/-- An invariant effective Cartier divisor gives a coherent equivariant ideal line bundle. -/
def equivariantIdealLineBundle : EquivariantLineBundle D.schemeEquivalenceRelation where
  bundle := Z.idealLineBundle
  transport := idealLineBundleTransport D Z hZ
  transport_self a h := by
    apply Iso.ext
    apply ObjectProperty.hom_ext
    exact congrArg Iso.hom (D.idealTransportAlongArrow_self Z.ideal hZ
      h.choose a h.choose_spec.1 h.choose_spec.2)
  transport_trans a b c hab hbc hac := by
    apply Iso.ext
    apply ObjectProperty.hom_ext
    exact congrArg Iso.hom (D.idealTransportAlongArrow_trans Z.ideal hZ a b c
      hab.choose hbc.choose hac.choose hab.choose_spec.1 hab.choose_spec.2
      hbc.choose_spec.1 hbc.choose_spec.2 hac.choose_spec.1 hac.choose_spec.2)
  transport_precompose k a b h h' := by
    have hr : k ≫ h.choose = h'.choose := D.relation_hom_ext
      (by rw [Category.assoc, h.choose_spec.1, h'.choose_spec.1])
      (by rw [Category.assoc, h.choose_spec.2, h'.choose_spec.2])
    have e := D.idealTransportAlongArrow_precompose Z.ideal hZ k h.choose h'.choose hr
      h.choose_spec.1 h.choose_spec.2 rfl rfl h'.choose_spec.1 h'.choose_spec.2
    rw [compIso_rfl, compIso_rfl] at e
    apply Iso.ext
    apply ObjectProperty.hom_ext
    exact congrArg Iso.hom e

/-- The divisor line bundle of an invariant effective Cartier divisor is equivariant. -/
def equivariantCartierLineBundle : EquivariantLineBundle D.schemeEquivalenceRelation :=
  (D.equivariantIdealLineBundle Z hZ).dual

@[simp]
theorem equivariantCartierLineBundle_bundle :
    (D.equivariantCartierLineBundle Z hZ).bundle = Z.lineBundle := rfl

end Langlands.GroupScheme.Descent.Datum
