import Langlands.Endoscopy.TwistedTransferFactor.CocenterPairing

/-! # Langlands characters on connected reductive groups by z-extension descent -/

noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Endoscopy.TwistedTransferFactor

open Langlands.GroupScheme Langlands.GroupScheme.AlgebraicFundamentalGroup
open TransferFactor CentreLattice

universe u

namespace CentralPairing

variable {F K W : Type u} [Field F] [Field K] [Algebra F K] [IsSepClosure F K] [Group W]
  {G : GroupScheme (Spec (CommRingCat.of F))}
  (σ : W →* (K ≃ₐ[F] K)) (P : TorusPairingFamily F K W)

/-- The torus presentation condition after pullback to one z-extension. -/
def AtExtension (hG : IsConnectedReductive G) (a : Cochain K W hG)
    (χ : rationalPoints G →* ℂˣ) (z : ZExtension G) : Prop :=
  ViaTorus σ P z.isZExtension.source_reductive (restrict z.isZExtension.source_reductive hG z.p a)
    (χ.comp (rationalPoints.map z.p))

/-- The classical character relation, tested on every z-extension. -/
def Pairs (hG : IsConnectedReductive G) (a : Cochain K W hG) (χ : rationalPoints G →* ℂˣ) : Prop :=
  Cocycle σ hG a ∧ ∀ z : ZExtension G, AtExtension σ P hG a χ z

/-- The coboundary parameter for a point of the dual centre. -/
def boundary (hG : IsConnectedReductive G) (t : Points (fundamentalGroup F G K hG)) : Cochain K W hG :=
  fun w => dualAct σ (fundamentalGroupGalois F G K hG) w t * t⁻¹

end CentralPairing

open CentralPairing

/-- Descent, comparison at any one extension, agreement with torus presentations,
functoriality and the group law on cohomology. -/
def ReductivePairingStatement : Prop :=
  ∀ (F K W : Type u) [Field F] [Field K] [Algebra F K] [IsSepClosure F K] [Group W]
    (σ : W →* (K ≃ₐ[F] K)) (art : Subgroup W → W → Kˣ) (P : TorusPairingFamily F K W),
    Toral.IsTorusCorrespondence F K σ art P →
    ∀ (G : GroupScheme (Spec (CommRingCat.of F))) (hG : IsConnectedReductive G),
    (∀ (a : Cochain K W hG), Cocycle σ hG a → ∃! χ, Pairs σ P hG a χ) ∧
    (∀ (a : Cochain K W hG) (χ : rationalPoints G →* ℂˣ) (z : ZExtension G),
      Pairs σ P hG a χ ↔ Cocycle σ hG a ∧ AtExtension σ P hG a χ z) ∧
    (∀ (a : Cochain K W hG) (χ : rationalPoints G →* ℂˣ), ViaTorus σ P hG a χ → Pairs σ P hG a χ) ∧
    (∀ (H : GroupScheme (Spec (CommRingCat.of F))) (hH : IsConnectedReductive H)
      (f : G ⟶ H) (b : Cochain K W hH) (ψ : rationalPoints H →* ℂˣ),
      Pairs σ P hH b ψ → Pairs σ P hG (restrict hG hH f b) (ψ.comp (rationalPoints.map f))) ∧
    (∀ (a b : Cochain K W hG) (χ ψ : rationalPoints G →* ℂˣ),
      Pairs σ P hG a χ → Pairs σ P hG b ψ → Pairs σ P hG (a * b) (χ * ψ)) ∧
    ∀ (t : Points (fundamentalGroup F G K hG)), Pairs σ P hG (boundary σ hG t) 1

end Langlands.Endoscopy.TwistedTransferFactor
