import Langlands.Stabilization.Ordinary.Local.TorusAdjointSelection

/-! # Marking a given maximal torus in a local adjoint twist -/

open AlgebraicGeometry CategoryTheory Langlands.GroupScheme Langlands.Endoscopy
open Langlands.GroupScheme.NumberFieldHasseKernel Langlands.GroupScheme.GaloisPointComparison
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.Ordinary.Local

/-- Conjugate an inner chart so that the given maximal torus becomes a
rational marking. A coboundary can be normalized to the identity, and an
identity cocycle requires no change of chart. -/
def AdjointTwistMarkingStatement : Prop :=
  ∀ (F : Type) [Field F] [CharZero F]
    (G A : GroupScheme (Spec (CommRingCat.of F))) (q : G ⟶ A) (hq : IsAdjointQuotient q),
    IsQuasiSplit G →
    let K := AlgebraicClosure F
    let R := CommAlgCat.of F K
    let B := GroupScheme.baseChange (baseMap F K)
    ∀ (b : TwistedConjugacy.Cocycle (K ≃ₐ[F] K) (GeometricPoints A)), IsLocallyConstant b.val →
    ∀ (J : GroupScheme (Spec (CommRingCat.of F))) (e : B.obj J ≅ B.obj G),
      IsConnectedReductive J → IsAdjointTwist F K hq b J e →
    ∀ (T : CommGroupScheme (Spec (CommRingCat.of F))) (k : T.toGrp ⟶ J), IsMaximalTorus k →
      ∃ (x : GeometricPoints G) (c : TwistedConjugacy.Cocycle (K ≃ₐ[F] K) (GeometricPoints A))
        (i : T.toGrp ⟶ G),
        let l := e ≪≫ (B.obj G).innerIso ((baseChangeCoeffEquiv F K G).symm x)
        let a := G.affinePointsTarget q R x
        IsLocallyConstant c.val ∧ (∀ σ, a * b.val σ = c.val σ * σ • a) ∧
        IsAdjointTwist F K hq c J l ∧ IsMaximalTorus i ∧ B.map k ≫ l.hom = B.map i ∧
        ((∃ y : GeometricPoints A, ∀ σ : K ≃ₐ[F] K, y * b.val σ = σ • y) → c.val = 1) ∧
        (b.val = 1 → x = 1)

end Langlands.Stabilization.Ordinary.Local
