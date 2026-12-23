import Langlands.Stabilization.Elliptic.RationalTransferSteps

/-! # Steps of the rationality of strongly regular Galois-stable classes

`StronglyRegularStableClassRationalStatement` (Kottwitz 1982, Theorem 4.1, for strongly
regular elements) split along Kottwitz's proof for a quasi-split group whose derived group
is simply connected: a lift of the class to a coset of the derived group through a rational
point of the torus of a field-defined Borel pair, and the rationality of the class inside
such a coset. -/

noncomputable section

namespace Langlands.Stabilization.Elliptic

open _root_.CategoryTheory _root_.AlgebraicGeometry
open GroupScheme GroupScheme.AlgebraicFundamentalGroup
open scoped CategoryTheory.MonObj

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

/-- Kottwitz (1982), proof of Theorem 4.1: in a quasi-split group with simply connected
derived group, a point over the algebraic closure whose geometric class is Galois stable is
the product of a rational point of the maximal torus of a field-defined Borel pair and a
point of the derived group. -/
def BorelTorusCosetLiftStatement : Prop :=
  ∀ {F : Type} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))},
    IsQuasiSplit G → (∀ a : Choice F G, IsSimplyConnected a.derived) →
    ∀ (a : Choice F G)
      (y : rationalPoints ((GroupScheme.baseChange (algebraBaseMap F (AlgebraicClosure F))).obj G)),
      IsGaloisStableClass (baseChangeBasePointsEquiv (algebraBaseMap F (AlgebraicClosure F)) G y) →
      ∃ (B : GroupScheme (Spec (CommRingCat.of F))) (i : B ⟶ G)
        (T : CommGroupScheme (Spec (CommRingCat.of F))) (j : T.toGrp ⟶ G),
        IsGeometricBorelSubgroup i ∧ IsBorelPair i j ∧
        ∃ (t : rationalPoints T.toGrp)
          (x : rationalPoints
            ((GroupScheme.baseChange (algebraBaseMap F (AlgebraicClosure F))).obj a.derived)),
          y = baseChangeSectionHom (algebraBaseMap F (AlgebraicClosure F)) G
                (rationalPoints.map j t) *
              rationalPoints.map
                ((GroupScheme.baseChange (algebraBaseMap F (AlgebraicClosure F))).map
                  a.derivedInclusion) x

/-- Kottwitz (1982), proof of Theorem 4.1, the translated Steinberg cross-section: in a
quasi-split group with simply connected derived group, let `t` be a rational point of the
maximal torus of a field-defined Borel pair. A point of the coset of `t` by the derived group
over the algebraic closure, whose centralizer is a maximal torus and whose geometric class
is Galois stable, is conjugate over the algebraic closure to `t` times a rational point of
the derived group. -/
def BorelTorusCosetRationalStatement : Prop :=
  ∀ {F : Type} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))},
    IsQuasiSplit G → (∀ a : Choice F G, IsSimplyConnected a.derived) →
    ∀ (a : Choice F G) {B : GroupScheme (Spec (CommRingCat.of F))} (i : B ⟶ G)
      {T : CommGroupScheme (Spec (CommRingCat.of F))} (j : T.toGrp ⟶ G),
      IsGeometricBorelSubgroup i → IsBorelPair i j →
      ∀ (t : rationalPoints T.toGrp)
        (x : rationalPoints
          ((GroupScheme.baseChange (algebraBaseMap F (AlgebraicClosure F))).obj a.derived))
        (y : rationalPoints
          ((GroupScheme.baseChange (algebraBaseMap F (AlgebraicClosure F))).obj G)),
      (((GroupScheme.baseChange (algebraBaseMap F (AlgebraicClosure F))).obj G).pointCentralizer
          y).IsRepresentedBy
        ((GroupScheme.baseChange (algebraBaseMap F (AlgebraicClosure F))).map a.inclusion) →
      IsGaloisStableClass (baseChangeBasePointsEquiv (algebraBaseMap F (AlgebraicClosure F)) G y) →
      y = baseChangeSectionHom (algebraBaseMap F (AlgebraicClosure F)) G
            (rationalPoints.map j t) *
          rationalPoints.map
            ((GroupScheme.baseChange (algebraBaseMap F (AlgebraicClosure F))).map
              a.derivedInclusion) x →
      ∃ (n : rationalPoints a.derived)
        (g : rationalPoints ((GroupScheme.baseChange (algebraBaseMap F (AlgebraicClosure F))).obj G)),
        g * y * g⁻¹ = baseChangeSectionHom (algebraBaseMap F (AlgebraicClosure F)) G
          (rationalPoints.map j t * rationalPoints.map a.derivedInclusion n)

/-- The lift to a coset of the derived group and the rationality inside such a coset give
`StronglyRegularStableClassRationalStatement`. -/
def StronglyRegularStableClassRationalReductionStatement : Prop :=
  BorelTorusCosetLiftStatement → BorelTorusCosetRationalStatement →
    StronglyRegularStableClassRationalStatement

end Langlands.Stabilization.Elliptic
