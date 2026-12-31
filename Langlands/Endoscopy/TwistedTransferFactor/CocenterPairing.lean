import Langlands.Endoscopy.TwistedTransferFactor.ZCentreLattice
import Langlands.Endoscopy.LocalDuality.FundamentalClasses
import Langlands.Endoscopy.TransferFactor.ToralRelativeStatements
import Langlands.GroupScheme.GaloisPointRational

/-! # Pairing central cocycles with rational points by maps to tori -/

noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Endoscopy.TwistedTransferFactor

open Langlands.GroupScheme Langlands.GroupScheme.AlgebraicFundamentalGroup
open TransferFactor LocalDuality CentreLattice

universe u

namespace CentralPairing

variable {F K W : Type u} [Field F] [Field K] [Algebra F K] [Group W]
  {G H : GroupScheme (Spec (CommRingCat.of F))}

/-- Cochains with values in the complex dual centre. -/
abbrev Cochain (K W : Type u) [Field K] [Algebra F K] (hG : IsConnectedReductive G) :=
  W → Points (fundamentalGroup F G K hG)

/-- The Weil cocycle equation on the dual centre. -/
abbrev Cocycle (σ : W →* (K ≃ₐ[F] K)) (hG : IsConnectedReductive G) :=
  IsDualCocycle σ (fundamentalGroupGalois F G K hG)

/-- Pullback along the map on algebraic fundamental groups. -/
def restrict (hG : IsConnectedReductive G) (hH : IsConnectedReductive H)
    (f : G ⟶ H) (c : Cochain K W hH) : Cochain K W hG :=
  (pull (fundamentalGroupMap F K G H hG hH f)) ∘ c

variable [IsSepClosure F K] (σ : W →* (K ≃ₐ[F] K)) (P : TorusPairingFamily F K W)

/-- Evaluate the torus correspondence using the canonical cocharacter comparison. -/
def torus {T : CommGroupScheme (Spec (CommRingCat.of F))} (hT : IsTorus T.toGrp)
    (c : Cochain K W hT.isConnectedReductive_of_fieldSplitting) : rationalPoints T.toGrp →* ℂˣ :=
  (P T ((pull (torusToFundamental F K T hT).toLinearMap) ∘ c)).comp
    (Abelianization.of.comp (GaloisPointComparison.rationalCoeffEquiv F T.toGrp).toMonoidHom)

/-- A torus presentation of the parameter and the resulting character along the same map. -/
def ViaTorus (hG : IsConnectedReductive G) (a : Cochain K W hG) (χ : rationalPoints G →* ℂˣ) : Prop :=
  ∃ (T : CommGroupScheme (Spec (CommRingCat.of F))) (hT : IsTorus T.toGrp)
    (q : G ⟶ T.toGrp) (b : Cochain K W hT.isConnectedReductive_of_fieldSplitting),
    Cocycle σ hT.isConnectedReductive_of_fieldSplitting b ∧
    restrict hG hT.isConnectedReductive_of_fieldSplitting q b = a ∧
    (torus P hT b).comp (rationalPoints.map q) = χ

end CentralPairing

open CentralPairing

/-- The torus correspondence defines a unique character by torus presentation when the
source has simply connected derived group. The rule is functorial on presentations. -/
def CocenterPairingStatement : Prop :=
  ∀ (F K W : Type u) [Field F] [Field K] [Algebra F K] [IsSepClosure F K] [Group W]
    (σ : W →* (K ≃ₐ[F] K)) (art : Subgroup W → W → Kˣ) (P : TorusPairingFamily F K W),
    Toral.IsTorusCorrespondence F K σ art P →
    (∀ (G : GroupScheme (Spec (CommRingCat.of F))) (hG : IsConnectedReductive G),
      HasSimplyConnectedDerivedGroup G → ∀ (a : Cochain K W hG), Cocycle σ hG a →
      ∃! χ, ViaTorus σ P hG a χ) ∧
    (∀ (T : CommGroupScheme (Spec (CommRingCat.of F))) (hT : IsTorus T.toGrp)
      (b : Cochain K W hT.isConnectedReductive_of_fieldSplitting) (χ : rationalPoints T.toGrp →* ℂˣ),
      ViaTorus σ P hT.isConnectedReductive_of_fieldSplitting b χ ↔
        Cocycle σ hT.isConnectedReductive_of_fieldSplitting b ∧ χ = torus P hT b) ∧
    ∀ (G H : GroupScheme (Spec (CommRingCat.of F))) (hG : IsConnectedReductive G)
      (hH : IsConnectedReductive H) (f : G ⟶ H) (c : Cochain K W hH)
      (χ : rationalPoints H →* ℂˣ), ViaTorus σ P hH c χ →
      ViaTorus σ P hG (restrict hG hH f c) (χ.comp (rationalPoints.map f))

end Langlands.Endoscopy.TwistedTransferFactor
