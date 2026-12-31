import Langlands.Endoscopy.TwistedTransferFactor.Omega
import Langlands.Endoscopy.TwistedTransferFactor.ZTwist

/-! # The auxiliary character and its variation with the embedding -/

noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Endoscopy.TwistedTransferFactor

open Parameter Generic Data Langlands.GroupScheme CentreLattice TransferFactor CentralPairing

universe u

namespace ZPair.Hom

variable {F K W : Type u} [Field F] [Field K] [Algebra F K] [IsSepClosure F K]
  [Group W] [TopologicalSpace W] {L : TwistedMatrixLGroup W} {a : W → ComplexGL L.n}
  {D : EndoscopicDatum L a} {J : MatrixLGroup W} {H : GroupScheme (Spec (CommRingCat.of F))}
  {z : ZExtension H} {d : DualRealization D K z J}

/-- The normalized auxiliary character on the central kernel of the z-extension. -/
def lambdaH (f : ZPair.Hom d) (P : TorusPairingFamily F K W) (n : Convention) :
    rationalPoints z.Z.toGrp →* ℂˣ :=
  n.normalize (torus P z.isZExtension.induced.isTorus f.parameter)

end ZPair.Hom

open ZPair

/-- Identification of the character with the pairing on the parameter, inversion, and
variation by the restriction of the upstairs character associated with the change of embedding. -/
def LambdaStatement : Prop :=
  ∀ (F K W : Type u) [Field F] [Field K] [Algebra F K] [IsSepClosure F K]
    [Group W] [TopologicalSpace W] [IsTopologicalGroup W]
    (σ : W →* (K ≃ₐ[F] K)) (art : Subgroup W → W → Kˣ) (P : TorusPairingFamily F K W),
    Toral.IsTorusCorrespondence F K σ art P →
    ∀ {L : TwistedMatrixLGroup W} {a : W → ComplexGL L.n} (D : EndoscopicDatum L a)
      (H : GroupScheme (Spec (CommRingCat.of F))) (z : ZExtension H)
      (J : MatrixLGroup W) (d : DualRealization D K z J),
    IsClosed (J.dual : Set (ComplexGL J.n)) → RespectsGalois d σ → ∀ f : ZPair.Hom d,
    (∀ n χ, Corresponds σ P n z.isZExtension.induced.isTorus.isConnectedReductive_of_fieldSplitting
      f.parameter χ ↔ χ = f.lambdaH P n) ∧
    f.lambdaH P .renormalized = (f.lambdaH P .prime)⁻¹ ∧
    ∀ (g : ZPair.Hom d), ∃! ν : W → Points (New K z), IsTwist f g ν ∧
      (∀ n, ∃! φ, Corresponds σ P n z.isZExtension.source_reductive ν φ ∧
        g.lambdaH P n = φ.comp (rationalPoints.map z.i) * f.lambdaH P n) ∧
      ((∃ t, ν = boundary σ z.isZExtension.source_reductive t) →
        ∀ n, g.lambdaH P n = f.lambdaH P n) ∧
      ((∃ c : Cochain K W z.isZExtension.target_reductive, ν = restrict
        z.isZExtension.source_reductive z.isZExtension.target_reductive z.p c) →
        ∀ n, g.lambdaH P n = f.lambdaH P n)

end Langlands.Endoscopy.TwistedTransferFactor
