import Langlands.Endoscopy.SimultaneousTransfer.GeometricNorm
import Langlands.GroupScheme.Reductive.PinningGroupIsoTransport

/-! # Transport of a geometric norm chart on the source side -/

noncomputable section
open CategoryTheory AlgebraicGeometry Langlands.GroupScheme
open scoped CategoryTheory.MonObj

namespace Langlands.Endoscopy.MW
open SimultaneousTransfer
universe u

namespace NormTransport
variable {k : Type u} [Field k] {G H J : GroupScheme (Spec (CommRingCat.of k))}

/-- Left coordinates for a comparison of spaces with image of the origin `s`. -/
def shift (E : G ≅ H) (s : rationalPoints H) : rationalPoints G ≃ rationalPoints H :=
  (rationalPoints.mapEquiv E).toEquiv.trans (Equiv.mulRight s)

variable [IsAffineHom G.X.hom] [IsAffineHom H.X.hom] [IsAffineHom J.X.hom]
  {α : G ≅ G} {β : H ≅ H} {θ : J ≅ J}

/-- The comparison carries the source pinning and origin. The torus quotient
map, torus automorphism and endoscopic coordinates stay unchanged. -/
def Carries (E : G ≅ H) (s : rationalPoints H) (N : NormChart α θ) (M : NormChart β θ) : Prop :=
  M.P = N.P.mapGroupIso E ∧ M.e = shift E s N.e ∧ M.Q = N.Q ∧ M.e' = N.e' ∧
  HEq M.a.torusIso N.a.torusIso ∧ HEq M.ξ N.ξ

end NormTransport
open NormTransport

/-- Transport along a two-sided comparison gives a chart with the same determinant,
Weyl condition, matching relation under comparison, and relative strong locus. -/
def NormTransportStatement : Prop :=
  ∀ {k : Type u} [Field k] {G H J : GroupScheme (Spec (CommRingCat.of k))}
    [IsAffineHom G.X.hom] [IsAffineHom H.X.hom] [IsAffineHom J.X.hom]
    (α : G ≅ G) (β : H ≅ H) (θ : J ≅ J) (E : G ≅ H) (s : rationalPoints H),
    α ≪≫ E = E ≪≫ adjointAt β s →
    (∀ x y, shift E s ((rationalTwist α).conj x y) =
      (rationalTwist β).conj (rationalPoints.mapEquiv E x) (shift E s y)) ∧
    ∀ N : NormChart α θ, ∃ M : NormChart β θ,
      Carries E s N M ∧ M.twistDet = N.twistDet ∧
      (M.WeylCompatibility ↔ N.WeylCompatibility) ∧
      (∀ δ x, M.Related δ (shift E s x) ↔ N.Related δ x) ∧
      (∀ δ, M.Strong δ ↔ N.Strong δ)

end Langlands.Endoscopy.MW
