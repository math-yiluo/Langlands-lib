import Langlands.Endoscopy.TwistedTransferFactor.ScaledCochain
import Langlands.Endoscopy.TransferFactor.ToralRelativeStatements

/-! # Pairing the two scaled systems on the quotient torus -/

noncomputable section
open CategoryTheory AlgebraicGeometry Multiplicative
open scoped CategoryTheory.MonObj
namespace Langlands.Endoscopy.TwistedTransferFactor

open Langlands.GroupScheme TransferFactor

universe u
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

/-- A family of χ-data together with its Weil form for the given reciprocity maps. -/
structure ChiForms {F K W V : Type u} [Field F] [Field K] [Algebra F K]
    [Group W] [AddCommGroup V] (q : W →* (K ≃ₐ[F] K)) (art : Subgroup W → W → Kˣ)
    (ρ : Representation ℤ (K ≃ₐ[F] K) V) (R : Finset V) where
  χ : V → Kˣ → ℂˣ
  χw : V → W → ℂˣ
  fieldData : IsChiDatum ρ R χ
  weilData : IsWeilChiDatum q ρ R χw
  agrees : ∀ x ∈ R, ∀ w ∈ plusStabilizer q ρ x, χw x w = χ x (art (plusStabilizer q ρ x) w)

/-- For the unscaled signed indices, orbit evaluation uses any lift of the norm
value. The ordered quotient of the scaled cocycles has the KS norm exponents. -/
def NormComparisonStatement : Prop :=
  ∀ {F K W V : Type u} [Field F] [Field K] [Algebra F K] [Group W] [AddCommGroup V]
    {q : W →* (K ≃ₐ[F] K)} {art : Subgroup W → W → Kˣ} {pair : TorusPairingFamily F K W},
    Toral.IsTorusCorrespondence F K q art pair →
    ∀ (U : CommGroupScheme (Spec (CommRingCat.of F))), IsTorus U.toGrp →
    ∀ (ρ : Representation ℤ (K ≃ₐ[F] K) V) (D : RootValues K V) (N : V → splitCharacters F K U),
    let τ := characterLattice.galoisRepresentation F K U
    let τY := cocharacterLattice.galoisRepresentation F K U
    let L := latticePairing ((CommGroupScheme.baseChange (algebraBaseMap F K)).obj U)
    let R := indivisible D.R
    SignedIndex ρ τ R (fun _ => 1) N →
    SignedIndex ρ τ R D.gScale (scaledRoot N D.gScale) →
    SignedIndex ρ τ R D.hScale (scaledRoot N D.hScale) →
    ∀ (C : OrbitChoices V W), IsChiChoice q ρ R C.reps C.S C.v₀ C.v₁ →
    ∀ (a b : ChiForms q art ρ R),
      let ζ := fun x w => b.χw x w / a.χw x w
      let c := C.unscaled q τ L N ζ
      let g := C.imageProduct q τ L R N ζ D.gScale
      let h := C.imageProduct q τ L R N ζ D.hScale
      let m := fun x => normExponent (typeTwo D.R x) (D.n x)
      IsDualCocycle q τY g ∧ IsDualCocycle q τY h ∧ IsDualCocycle q τY (g / h) ∧
      g / h = ∏ x ∈ C.reps, (c x) ^ (m x) ∧
      (∀ x ∈ C.reps, IsDualCocycle q τY (c x) ∧
        ∀ (d : Lie.AffinePoints U.toGrp F) (t : Kˣ),
        IsOrbitLift ρ x (pointValues F K U d (ofAdd (N x))) t →
        pair U (c x) (Abelianization.of d) = b.χ x t / a.χ x t) ∧
      ∀ (d : Lie.AffinePoints U.toGrp F) (t : V → Kˣ),
        (∀ x ∈ C.reps, IsOrbitLift ρ x (pointValues F K U d (ofAdd (N x))) (t x)) →
        let M := ∏ x ∈ C.reps, (b.χ x (t x) / a.χ x (t x)) ^ (m x)
        pair U (g / h) (Abelianization.of d) = M ∧
        pair U (h / g) (Abelianization.of d) = M⁻¹

end Langlands.Endoscopy.TwistedTransferFactor
