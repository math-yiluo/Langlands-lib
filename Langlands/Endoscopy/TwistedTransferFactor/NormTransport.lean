import Langlands.Endoscopy.TwistedTransferFactor.Norm
import Langlands.GroupScheme.GaloisPointRational

noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Endoscopy.TwistedTransferFactor
open Langlands.GroupScheme SimultaneousTransfer

universe u
variable {K : Type u} [Field K] {G H : GroupScheme (Spec (CommRingCat.of K))}
  [IsAffineHom G.X.hom] [IsAffineHom H.X.hom] {θ : G ≅ G} {β : H ≅ H}

/-- The torus square of KS (3.3.1) in two charts, with conjugating points and a
simultaneous translation of the two origins by `u` and its quotient. -/
def CarriesDiagram (N M : NormChart θ β) (g : MulAut (rationalPoints G))
    (h : MulAut (rationalPoints H)) : Prop :=
  ∃ (s : rationalPoints N.P.torus.toGrp ≃* rationalPoints M.P.torus.toGrp)
    (r : rationalPoints N.Q.torus.toGrp ≃* rationalPoints M.Q.torus.toGrp)
    (x : rationalPoints G) (y : rationalPoints H) (u : rationalPoints M.P.torus.toGrp),
    (∀ t, r (N.ξPoints t) = M.ξPoints (s t)) ∧
    (∀ t, g (N.sourceT t) = x⁻¹ * M.sourceT (s t) * x) ∧
    (∀ v, h (N.targetT v) = y⁻¹ * M.targetT (r v) * y) ∧
    g N.e = (rationalTwist θ).conj x (M.sourceT u * M.e) ∧
    h N.e' = (rationalTwist β).conj y (M.targetT (M.ξPoints u) * M.e')

/-- Invariance under coordinate change and descent along the coefficient action,
provided the torus square and the origins transform compatibly. -/
def NormTransportStatement : Prop :=
  (∀ {K : Type u} [Field K]
    (G H : GroupScheme (Spec (CommRingCat.of K))) [IsAffineHom G.X.hom] [IsAffineHom H.X.hom]
    (θ : G ≅ G) (β : H ≅ H) (N M : NormChart θ β)
    (g : MulAut (rationalPoints G)) (h : MulAut (rationalPoints H)),
    Function.Commute g (rationalPoints.mapEquiv θ) →
    Function.Commute h (rationalPoints.mapEquiv β) → CarriesDiagram N M g h →
    ∀ γH, g '' classImage N γH = classImage M (h γH)) ∧
  ∀ {F : Type u} [Field F]
    (G H : GroupScheme (Spec (CommRingCat.of F))) [IsAffineHom G.X.hom] [IsAffineHom H.X.hom]
    (θ : G ≅ G) (β : H ≅ H)
    (N : NormChart ((GroupScheme.baseChange (toAlgebraicClosure F)).mapIso θ)
      ((GroupScheme.baseChange (toAlgebraicClosure F)).mapIso β))
    (σ : AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F),
    let g := GaloisPointComparison.rationalConjugate F (AlgebraicClosure F) G σ
    let h := GaloisPointComparison.rationalConjugate F (AlgebraicClosure F) H σ
    CarriesDiagram N N g h → ∀ γH, g '' classImage N γH = classImage N (h γH)

end Langlands.Endoscopy.TwistedTransferFactor
