import Langlands.Endoscopy.MW.PinnedParameters
import Langlands.Endoscopy.TwistedTransferFactor.Omega

/-! # Comparison of central characters with the twisted transfer factor -/

noncomputable section
open CategoryTheory AlgebraicGeometry Langlands.GroupScheme
open scoped CategoryTheory.MonObj

namespace Langlands.Endoscopy.MW
open Parameter Generic Data TwistedTransferFactor CentralPairing

variable {F : Type} [Field F] {W : Type} [Group W] [TopologicalSpace W]
  (ρ : W →ₜ* (AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F))
  {G : GroupScheme (Spec (CommRingCat.of F))} (hG : IsConnectedReductive G)

/-- Forget the continuity data of a central parameter. -/
def centralCochain (a : CentralParameters ρ hG) : CentralPairing.Cochain (AlgebraicClosure F) W hG :=
  fun w => Cover.AnalyticDual.character _ (a.val w)

variable [CharZero F] [TopologicalSpace F] (L : TorusLaw ρ)
  (P : TransferFactor.TorusPairingFamily F (AlgebraicClosure F) W)

/-- Equality of the two character laws on continuous torus cocycles. -/
def TorusAgreement : Prop :=
  ∀ (T : CommGroupScheme (Spec (CommRingCat.of F))) (hT : IsTorus T.toGrp) b,
    L.assign T hT b = torus P hT (centralCochain ρ _ b)

/-- Agreement after restriction to a torus on which the parameter is continuous.
The original cochain on the larger target need only satisfy the cocycle equation. -/
def TorusPullbackAgreement : Prop :=
  ∀ (T U : CommGroupScheme (Spec (CommRingCat.of F))) (hT : IsTorus T.toGrp)
    (hU : IsTorus U.toGrp) (g : T ⟶ U) b c,
    Cocycle ρ.toMonoidHom hU.isConnectedReductive_of_fieldSplitting c →
    restrict hT.isConnectedReductive_of_fieldSplitting hU.isConnectedReductive_of_fieldSplitting
      (CommGroupScheme.groupHom g) c = centralCochain ρ _ b →
    L.assign T hT b = (torus P hU c).comp (rationalPoints.map (CommGroupScheme.groupHom g))

/-- The torus presentation at one z-extension uses a continuous parameter. -/
def ContinuousPresentation (a : CentralParameters ρ hG) (χ : rationalPoints G →* ℂˣ)
    (z : ZExtension G) : Prop :=
  let hH := z.isZExtension.source_reductive
  ∃ (T : CommGroupScheme (Spec (CommRingCat.of F))) (hT : IsTorus T.toGrp)
    (q : z.H ⟶ T.toGrp), ∃ b,
    pullParameter ρ hH hT.isConnectedReductive_of_fieldSplitting q b =
      pullParameter ρ hH hG z.p a ∧
    (torus P hT (centralCochain ρ _ b)).comp (rationalPoints.map q) = χ.comp (rationalPoints.map z.p)

/-- Comparison on continuous presentations, unrestricted presentations and
matrix representatives in both transfer-factor conventions. -/
def CharacterComparisonStatement : Prop :=
  ∀ {F : Type} [Field F] [CharZero F] [TopologicalSpace F] [IsTopologicalRing F]
    [T2Space F] [LocallyCompactSpace F] [SecondCountableTopology F]
    {W : Type} [Group W] [TopologicalSpace W]
    (ρ : W →ₜ* (AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F)) (L : TorusLaw ρ)
    (P : TransferFactor.TorusPairingFamily F (AlgebraicClosure F) W), TorusAgreement ρ L P →
    (∀ art, TransferFactor.IsTorusCorrespondence F (AlgebraicClosure F) ρ.toMonoidHom art P →
      TorusPullbackAgreement ρ L P) ∧
    ∀ (R : CharacterFamily ρ), ExtendsLaw ρ L R →
    ∀ (G : GroupScheme (Spec (CommRingCat.of F))) (hG : IsConnectedReductive G)
      (a : CentralParameters ρ hG),
      (∀ z χ, ContinuousPresentation ρ hG P a χ z ↔ χ = R G hG a) ∧
      Pairs ρ.toMonoidHom P hG (centralCochain ρ hG a) (R G hG a) ∧
      (TorusPullbackAgreement ρ L P →
        ∀ χ, Pairs ρ.toMonoidHom P hG (centralCochain ρ hG a) χ ↔ χ = R G hG a) ∧
      ∀ [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom]
        (d : GaloisPinningData F (AlgebraicClosure F) G) ω, RealizesCharacters hG d ρ R ω →
        ∀ b, InPinnedCoordinates hG d ρ a b →
        ∀ (M : TwistedMatrixLGroup W) (e : CentreChart ρ.toMonoidHom hG M) m,
        Represents e m (centralCochain ρ hG a) → ∀ n : Convention,
        Omega P n e m (n.normalize (ω (centralClass _ _ b))) ∧
        (TorusPullbackAgreement ρ L P →
          ∀ χ, Omega P n e m χ ↔ χ = n.normalize (ω (centralClass _ _ b)))

end Langlands.Endoscopy.MW
