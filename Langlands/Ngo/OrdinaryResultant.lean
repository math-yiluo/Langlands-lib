import Langlands.Ngo.Ordinary

/-! # The exponent of the ordinary Lie algebra fundamental lemma -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000

open CategoryTheory AlgebraicGeometry Opposite
open scoped ValuativeRel

namespace Langlands.Ngo
universe u i y v

/-- Evaluate the full twisted discriminant directly on a disc, without a frame. -/
def ToralTwist.discDiscriminant {k L : Type u} [Field k] [Field L]
    {I : Type i} [Finite I] {X : Type u} {Y : Type y} [AddCommGroup X] [AddCommGroup Y]
    {R : RootDatum I X Y} {S : Scheme.{u}} {f : S ⟶ Spec (.of k)} {D : Type v} [Group D]
    {ρ : EtaleRightTorsor S D} {a : D →* R.Aut} (A : ToralTwist f ρ a)
    {r : Spec (.of (PowerSeries L)) ⟶ S} (c : Over.mk r ⟶ A.base.bundle) : PowerSeries L :=
  (Spec.preimage (c.left ≫ A.discriminant.left ≫
    Limits.pullback.fst (discriminantLine k).hom f :
    Spec (.of (PowerSeries L)) ⟶ Spec (.of (Polynomial k)))).hom Polynomial.X

attribute [local instance] OrdinaryPair.baseField OrdinaryPair.field OrdinaryPair.valuation
  OrdinaryPair.topology OrdinaryPair.localField OrdinaryPair.algebra

namespace OrdinaryPair
variable (P : OrdinaryPair.{u,i,y})

/-- The pullback of the endoscopic parameter to the geometric disc. -/
def geometricParameter : Over.mk P.geometricDisc ⟶ P.B.base.bundle :=
  (Over.homMk P.geometricDisc (Category.comp_id _) :
    Over.mk P.geometricDisc ⟶ Over.mk (𝟙 _)) ≫ P.section₀

/-- The order difference divided by two, computed without choosing a frame
or representatives of the complementary pairs of roots. -/
def exponent : ℕ :=
  ((P.A.discDiscriminant (P.geometricParameter ≫ P.ν)).order.toNat -
    (P.B.discDiscriminant P.geometricParameter).order.toNat) / 2

end OrdinaryPair

/-- The generic regularity test makes both discriminant orders finite and the
complementary product computes the same exponent for every choice. -/
def OrdinaryResultantStatement : Prop :=
  ∀ P : OrdinaryPair.{u,i,y},
    Nonempty (P.d.P.F.obj (op (Over.mk P.geometricDisc))) ∧
    (∃ T, IsComplementaryHalf P.D.datum P.d.H.datum T) ∧
    ∀ (a : P.d.P.F.obj (op (Over.mk P.geometricDisc))) {T : Finset P.D.X}
      (h : IsComplementaryHalf P.D.datum P.d.H.datum T),
    let D := P.A.discDiscriminant (P.geometricParameter ≫ P.ν)
    let E := P.B.discDiscriminant P.geometricParameter
    D ≠ 0 ∧ E ≠ 0 ∧ P.resultant a h ≠ 0 ∧
    D = E * (-1) ^ T.card * P.resultant a h ^ 2 ∧
    D.order.toNat = E.order.toNat + 2 * (P.resultant a h).order.toNat ∧
    (P.resultant a h).order.toNat = P.exponent

end Langlands.Ngo
