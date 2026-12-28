import Langlands.Endoscopy.TwistedTransferFactor.EmbeddingRatio
import Langlands.Endoscopy.TwistedTransferFactor.NormMultiplier

/-! # Evaluating the change of the comparison cocycle on the quotient torus -/

noncomputable section
open CategoryTheory AlgebraicGeometry Multiplicative
open scoped CategoryTheory.MonObj
namespace Langlands.Endoscopy.TwistedTransferFactor

open Langlands.GroupScheme TransferFactor Parameter
universe u v y
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false

namespace RatioTorus

variable {F K W V X Y : Type u} [Field F] [Field K] [Algebra F K] [Group W]
  [AddCommGroup V] [AddCommGroup X] [AddCommGroup Y] {n₁ n₂ : ℕ}
  {q : W →* (K ≃ₐ[F] K)} {τ : Representation ℤ (K ≃ₐ[F] K) X}
  {τY : Representation ℤ (K ≃ₐ[F] K) Y} {L : X →ₗ[ℤ] Y →ₗ[ℤ] ℤ}
  {R : Finset V} {N : V → X} {m₁ m₂ : V → ℕ}
  {j₁ : (Multiplicative Y →* ℂˣ) →* ComplexGL n₁} {j₂ : (Multiplicative Y →* ℂˣ) →* ComplexGL n₂}
  {M₁ : NormModel q τ τY L R N m₁ j₁} {M₂ : NormModel q τ τY L R N m₂ j₂}
  {A : Type v} [Group A] {π : A →* W} {i : (Multiplicative Y →* ℂˣ) →* A}
  {B : Type y} [CommGroup B] (T : RatioTorus π i B)

/-- Ratios arising from the two scaled systems with the same original Weil χ-data. -/
def FromEmbeddings (G : M₁.InAmbient π i) (H : M₂.InAmbient π i) (χ : V → W → ℂˣ)
    (a : W → B) : Prop :=
  ∃ g h, G.Represents χ g ∧ H.Represents χ h ∧ T.IsRatio g h a

/-- The change of ratios lifted to the smaller dual torus. -/
def Measures (a a' : W → B) (δ : W → Multiplicative Y →* ℂˣ) : Prop :=
  ∀ w, a' w = T.ι (δ w) * a w

end RatioTorus

/-- Evaluating the change from the two mapped embeddings gives the inverse change of II.
Evaluating the reciprocal gives the change of II itself. -/
def RatioPairingStatement : Prop :=
  ∀ {F K W V : Type u} [Field F] [Field K] [Algebra F K] [IsGalois F K] [Group W]
    [AddCommGroup V] {q : W →* (K ≃ₐ[F] K)} {art : Subgroup W → W → Kˣ}
    {pair : TorusPairingFamily F K W}, Toral.IsTorusCorrespondence F K q art pair →
    ∀ (U : CommGroupScheme (Spec (CommRingCat.of F))), IsTorus U.toGrp →
    ∀ (ρ : Representation ℤ (K ≃ₐ[F] K) V) (D : RootValues K V) (A : V → Kˣ)
      (d : Lie.AffinePoints U.toGrp F) (N : V → splitCharacters F K U),
    let UK := (CommGroupScheme.baseChange (algebraBaseMap F K)).obj U
    let τ := characterLattice.galoisRepresentation F K U
    let τY := cocharacterLattice.galoisRepresentation F K U
    let L := latticePairing UK
    let R := indivisible D.R
    SignedIndex ρ τ R D.gScale (scaledRoot N D.gScale) →
    SignedIndex ρ τ R D.hScale (scaledRoot N D.hScale) →
    ∀ (C : OrbitChoices V W), IsChiChoice q ρ R C.reps C.S C.v₀ C.v₁ →
    D.PairedChange q art pair ρ A U d N C →
    ∀ {n₁ n₂ : ℕ} {j₁ : (Multiplicative (cocharacterLattice UK) →* ℂˣ) →* ComplexGL n₁}
      {j₂ : (Multiplicative (cocharacterLattice UK) →* ℂˣ) →* ComplexGL n₂}
      {M₁ : NormModel q τ τY L R N D.gScale j₁} {M₂ : NormModel q τ τY L R N D.hScale j₂}
      {E : Type v} [Group E] {π : E →* W} {i : (Multiplicative (cocharacterLattice UK) →* ℂˣ) →* E}
      {B : Type y} [CommGroup B] (T : RatioTorus π i B), Function.Injective T.ι →
      ∀ (G : M₁.InAmbient π i) (H : M₂.InAmbient π i) (x : ChiForms q art ρ R),
      (∃ a, T.FromEmbeddings G H x.χw a) ∧ (∃! P, D.IsSecond ρ A x.χ P) ∧
      ∀ (x' : ChiForms q art ρ R) a a', T.FromEmbeddings G H x.χw a →
        T.FromEmbeddings G H x'.χw a' → (∃! δ, T.Measures a a' δ) ∧
        ∀ δ, T.Measures a a' δ → IsDualCocycle q τY δ ∧
          ∀ P P', D.IsSecond ρ A x.χ P → D.IsSecond ρ A x'.χ P' →
            pair U δ (Abelianization.of d) = P.deltaII / P'.deltaII ∧
            pair U δ⁻¹ (Abelianization.of d) = P'.deltaII / P.deltaII

end Langlands.Endoscopy.TwistedTransferFactor
