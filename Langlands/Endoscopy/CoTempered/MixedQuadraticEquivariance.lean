import Langlands.Endoscopy.CoTempered.MixedColumnGalois
import Langlands.Endoscopy.CoTempered.MixedTraceSum

/-! # Quadratic Galois equivariance on local L-parameters for the general linear group -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered
open Parameter Parameter.LocalKind MixedOperators Langlands.Weil.Local Langlands.LocalFactor
open CommonClosure Correspondence BaseChange

universe u t l

/-- Pullback by the nonidentity automorphism of a quadratic extension corresponds to
conjugation of the Weil argument of the L-parameter, with the Deligne factor unchanged. -/
def QuadraticLClassEquivarianceStatement : Prop :=
  ∀ {p : ℕ} [Fact p.Prime] {F : PadicField.{u} p} {E : Extension F}
    (s : QuadraticWeilLift F E) (σ : E.field ≃ₐ[F.Carrier] E.field),
    σ ≠ 1 → σ * σ = 1 → (letI := (fieldData F E).topology; Continuous σ) →
    ∀ (c : FullMap.{u,t,max u l} (E.asPadicField (p := p))),
    IsFullCorrespondence (E.asPadicField (p := p)) c →
    ∀ (N : ℕ+) (φ : LRep nonarchimedean (localWeilGroup (E.asPadicField (p := p))) N)
      (A B : AutomorphicObject.{u,max u l} (E.asPadicField (p := p)) N),
    GLNormalization.onLClasses (E.asPadicField (p := p)) c N (lClassOf φ) =
      automorphicClassOf (E.asPadicField (p := p)) A →
    GLNormalization.onLClasses (E.asPadicField (p := p)) c N
        (lClassOf (changeWeil (GeometricColumn.conjugation s) φ)) =
      automorphicClassOf (E.asPadicField (p := p)) B →
    letI := (fieldData F E).topology
    Nonempty (Representation.Equiv (A.obj.representation.comp (entrywiseAut σ N).toMonoidHom)
      B.obj.representation)

end Langlands.Endoscopy.CoTempered
