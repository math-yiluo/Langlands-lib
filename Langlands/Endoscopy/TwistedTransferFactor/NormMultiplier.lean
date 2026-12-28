import Langlands.Endoscopy.TwistedTransferFactor.NormComparison
import Langlands.Endoscopy.TwistedTransferFactor.SignedChoices

/-! # The second factor and the ordered quotient of the norm cocycles -/

noncomputable section
open CategoryTheory AlgebraicGeometry Multiplicative
open scoped CategoryTheory.MonObj
namespace Langlands.Endoscopy.TwistedTransferFactor

open Langlands.GroupScheme TransferFactor

universe u
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

/-- The two products on the actual root fields and the change of their value
computed on the quotient torus by both orders of the scaled cocycle ratio. -/
def RootValues.PairedChange {F K W V : Type u} [Field F] [Field K] [Algebra F K]
    [IsGalois F K] [Group W] [AddCommGroup V] (D : RootValues K V)
    (q : W →* (K ≃ₐ[F] K)) (art : Subgroup W → W → Kˣ) (pair : TorusPairingFamily F K W)
    (ρ : Representation ℤ (K ≃ₐ[F] K) V) (A : V → Kˣ)
    (U : CommGroupScheme (Spec (CommRingCat.of F))) (d : Lie.AffinePoints U.toGrp F)
    (N : V → splitCharacters F K U) (C : OrbitChoices V W) : Prop :=
  let R := indivisible D.R
  let τ := characterLattice.galoisRepresentation F K U
  let τY := cocharacterLattice.galoisRepresentation F K U
  let L := latticePairing ((CommGroupScheme.baseChange (algebraBaseMap F K)).obj U)
  ∀ a b : ChiForms q art ρ R,
    let ζ := fun x w => b.χw x w / a.χw x w
    let g := C.imageProduct q τ L R N ζ D.gScale
    let h := C.imageProduct q τ L R N ζ D.hScale
    IsDualCocycle q τY (g / h) ∧ IsDualCocycle q τY (h / g) ∧
    (∃! P, D.IsSecond ρ A a.χ P) ∧ (∃! P', D.IsSecond ρ A b.χ P') ∧
    ∀ P P', D.IsSecond ρ A a.χ P → D.IsSecond ρ A b.χ P' →
      pair U (g / h) (Abelianization.of d) = P'.deltaII / P.deltaII ∧
      pair U (h / g) (Abelianization.of d) = P.deltaII / P'.deltaII

/-- Use the same Galois representatives for the second term and the Weil cochains. -/
def NormMultiplierStatement : Prop :=
  ∀ {F K W V : Type u} [Field F] [Field K] [Algebra F K] [IsGalois F K] [Group W]
    [AddCommGroup V] {q : W →* (K ≃ₐ[F] K)} {art : Subgroup W → W → Kˣ}
    {pair : TorusPairingFamily F K W}, Toral.IsTorusCorrespondence F K q art pair →
    ∀ (U : CommGroupScheme (Spec (CommRingCat.of F))), IsTorus U.toGrp →
    ∀ (ρ : Representation ℤ (K ≃ₐ[F] K) V) (D : RootValues K V) (A : V → Kˣ)
      (N : V → splitCharacters F K U),
    let τ := characterLattice.galoisRepresentation F K U
    let R := indivisible D.R
    SignedIndex ρ τ R (fun _ => 1) N →
    SignedIndex ρ τ R D.gScale (scaledRoot N D.gScale) →
    SignedIndex ρ τ R D.hScale (scaledRoot N D.hScale) →
    (∀ x ∈ R, ∀ σ, ∃ w, ρ (q w) x = ρ σ x) →
    ∀ (hv : D.Valid ρ) (hr : D.Regular) (hA : IsADatum ρ D.R A),
    let E := D.roots ρ hv hr hA
    (∃ P, E.Selects P) ∧ ∀ P, E.Selects P →
      ∃ C : OrbitChoices V W, C.reps = E.selectedReps P ∧
        IsChiChoice q ρ R C.reps C.S C.v₀ C.v₁ ∧
        ∀ d : Lie.AffinePoints U.toGrp F, (∀ x ∈ R, pointValues F K U d (ofAdd (N x)) = D.z x) →
          D.PairedChange q art pair ρ A U d N C

end Langlands.Endoscopy.TwistedTransferFactor
