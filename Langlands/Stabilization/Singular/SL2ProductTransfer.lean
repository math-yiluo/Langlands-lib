import Langlands.Stabilization.Singular.CentralProductQuotient
import Langlands.Stabilization.Elliptic.SL2.Determinant
import Langlands.Endoscopy.EllipticSL2.Scheme
import Langlands.GroupScheme.Products
import Langlands.GroupScheme.SpecialLinearWeilRootGroups
import Langlands.Global.AdelicGroupPolish

/-! # The rank-one signed orbital identity with an identity coordinate -/

universe u

namespace Langlands.Stabilization.Singular

open _root_.AlgebraicGeometry _root_.CategoryTheory GroupScheme Global Elliptic
open CategoryTheory.MonoidalCategory Endoscopy.EllipticSL2
open MeasureTheory BaseChange TraceFormula QuotientIntegration
open scoped CategoryTheory.MonObj

attribute [local instance high] leftQuotientMeasurableSpace
attribute [local instance] leftQuotient_borelSpace

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

/-- On product tests the determinant-weighted orbital comparison follows from the
rank-one comparison. The matching point has just one adelic class in its fibre. -/
def SL2ProductTransferStatement : Prop :=
  ∀ (F : Type u) [Field F] [NumberField F] (d : F) [Fact (¬ IsSquare d)]
    (z : Torus d), z.val.val.im ≠ 0 →
    let S := SL2.group F
    letI : IsAffine S.X.left := SpecialLinear.isAffine_groupScheme _ _
    let T := (schemeTorus d).toGrp
    let X := AdelicGroupPoints F S
    let t := (rationalTorusEquiv d).symm z
    let x := (productPointsEquiv S S (𝟙_ _)).symm (rationalSection d z, 1)
    let y := (productPointsEquiv T S (𝟙_ _)).symm (t, 1)
    let w := ConjClasses.mk (extendSection F (S ⊗ S) (AlgebraicClosure F) x)
    let v := ConjClasses.mk (extendSection F (T ⊗ S) (AlgebraicClosure F) y)
    let A := AdelicClasses F S (SL2.geometric z)
    let B := AdelicClasses F (S ⊗ S) w
    Nonempty (AdelicClasses F (T ⊗ S) v) ∧
    (∀ c : AdelicClasses F (T ⊗ S) v,
      c.val = ConjClasses.mk (extendSection F (T ⊗ S) (Adeles F) y)) ∧
    ∃ e : A ≃ B,
      (∀ a (p : AdelicGroupPoints F (S ⊗ S)), ConjClasses.mk p = (e a).val ↔
        ConjClasses.mk (productPointsEquiv S S _ p).1 = a.val ∧
          (productPointsEquiv S S _ p).2 = 1) ∧
      ∀ (L : SL2.Labels z) (r : A → X), (∀ a, ConjClasses.mk (r a) = a.val) →
        (∀ b : B, ConjClasses.mk ((productPointsEquiv S S
          ((algSpec (CommRingCat.of F)).obj (.op (CommAlgCat.of F (Adeles F))))).symm
            (r (e.symm b), 1)) = b.val) ∧
        ∀ (ν : ∀ a, Measure (LeftQuotient (twistedCentralizer (MonoidHom.id X) (r a)))),
        (∀ a, SFinite (ν a)) →
        ∀ (f g : X → ℂ) (h : AdelicGroupPoints F T → ℂ),
          HasSum (fun a => SL2.sign d (L.adelic a) * orbitalIntegral (r a) (ν a) f)
            (h (extendSection F T (Adeles F) t)) →
          HasSum (fun b : B =>
            let a := e.symm b
            SL2.sign d (L.adelic a) * orbitalIntegral (r a, (1 : X))
              (centralProductQuotient (r a) 1 (ν a)) (fun p => f p.1 * g p.2))
            (h (extendSection F T (Adeles F) t) * g 1)

end Langlands.Stabilization.Singular
