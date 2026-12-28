import Langlands.Stabilization.Descent.CentralizerDescent
import Langlands.Stabilization.Descent.DescentFixed

/-! # The fixed component order in MW VII.3.2 and VII.5.8 -/

noncomputable section
namespace Langlands.Stabilization.Descent

open Global Field GeometricCoefficients StableParameters TwistedElliptic
open GroupScheme Endoscopy.TwistedConjugacy Endoscopy.Weighted.OrbitalGerm
open scoped CategoryTheory.MonObj Classical

universe u

namespace DescentXi

variable {F : Type} [Field F] [NumberField F] {V : Finset (Place F)} {A : Input F V}
  (a : A.Point)

abbrev Z := Input.fullGroup (A := A) a

attribute [local instance] Input.fullGroupSmooth Input.fullGroupAffine

def connected : Subgroup (Geom (Z (A := A) a)) :=
  let G := Z (A := A) a
  ((identityComponent G).affinePointsTarget (identityComponentι G)
    (CommAlgCat.of F (AlgebraicClosure F))).range

/-- The geometric component projection in the quotient coordinates used
by the chamber comparison. -/
structure Projection (Q : Type) [Group Q] [MulDistribMulAction (absoluteGaloisGroup F) Q] where
  π : Geom (Z (A := A) a) →* Q
  onto : Function.Surjective π
  kernel : π.ker = connected (A := A) a
  equivariant : ∀ σ : Gal F, ∀ x : Geom (Z (A := A) a),
    π (σ • x) = (show absoluteGaloisGroup F from σ) • π x

variable {S : System.{u} F V} {P : S.Parameters} {i : S.Inner}
  {x : (P.data i.val).Param} (D : P.CentralizerData i x)

/-- The common evaluation before inserting either component factor. -/
def base : Dist (S.input i.val).ordinary :=
  ((D.model.ambient.tau : ℂ) * (D.model.central.tau : ℂ)⁻¹) •
    D.stableUnipotent.comp (D.descent.comp (S.input i.val).stable.classOf)

end DescentXi

open DescentXi

/-- VII.5.8(4) and the precise compatibility test for the two printed
normalizations when all other factors and tests agree. -/
def DescentXiStatement : Prop :=
  DescentComponentsStatement → DescentFixedStatement →
  ∀ {F : Type} [Field F] [NumberField F] {V : Finset (Place F)}
    {S : System.{u} F V} (P : S.Parameters) (i : S.Inner)
    (H : Chambers (P.data i.val).source) (q : Pair (P.data i.val).source),
    H.Normalized q →
    ∀ (D : P.CentralizerData i q.classOf) (R : (P.data i.val).Outside)
      {I G : Type} [Group I] [Group G]
      [MulDistribMulAction (absoluteGaloisGroup F) I] [MulDistribMulAction (absoluteGaloisGroup F) G]
      {U : DescentInclusion (absoluteGaloisGroup F) I G}
      (C : DescentComponents U) (_ : DescentFixed.Diagram H q C)
      (_ : Projection (A := S.input i.val) D.epsilon C.Q),
      Nonempty (Input.FixedXi (A := S.input i.val) D.epsilon ≃ H.fix q) ∧
      (D.model.Elliptic → R.GoodLevel q.classOf →
        let m := Nat.card (H.fix q)
        D.auxiliary R = (m : ℂ) • base D ∧
        D.auxiliary R = (m : ℂ)^2 • ((m : ℂ)⁻¹ • base D) ∧
        (D.auxiliary R = (m : ℂ)⁻¹ • base D ↔ m = 1 ∨ base D = 0) ∧
        ∀ f, D.auxiliary R f = (m : ℂ)⁻¹ * base D f ↔ m = 1 ∨ base D f = 0)

end Langlands.Stabilization.Descent
