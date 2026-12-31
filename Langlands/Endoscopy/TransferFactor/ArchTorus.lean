import Langlands.Endoscopy.TransferFactor.Torus
import Langlands.Endoscopy.TransferFactor.ArchFactors

/-! # The archimedean five-term product for a torus -/

noncomputable section
universe u v
open CategoryTheory AlgebraicGeometry Langlands.GroupScheme
open scoped CategoryTheory.MonObj
open Langlands.Endoscopy.LocalDuality Langlands.Endoscopy.Data Langlands.Endoscopy.Parameter

namespace Langlands.Endoscopy.TransferFactor.Arch

open TorusCase in
/-- For a real or complex torus the ordinary product with the sign pairings
is the character given by the comparison cocycle of the two Weil sections.
The relative factor evaluates it at the quotient of the points. -/
def TorusTransferStatement : Prop :=
  ∀ (F K : Type u) [Field F] [CharZero F] [Field K] [Algebra F K] [IsSepClosure F K]
    [Fact (Nonempty (F ≃+* ℝ) ∨ Nonempty (F ≃+* ℂ))]
    (G : GroupScheme (Spec (CommRingCat.of F))) [IsAffineHom G.X.hom]
    (a : AlgebraicFundamentalGroup.Choice F G), IsTorus G →
    ∀ {W : Type v} [Group W] [TopologicalSpace W] {L : TwistedMatrixLGroup W}
      {z : W → ComplexGL L.n} (D : EndoscopicDatum L z) (q : W →* (K ≃ₐ[F] K))
      (j : (Multiplicative (a.lattice K) →* ℂˣ) →* ComplexGL L.n)
      (s₀ sH : W → ComplexGL L.n),
    let P := pairing F K a
    let b := base F K a
    let x := rootHom L.n
    let ρX := characterLattice.galoisRepresentation F K a.torus
    let ρY := cocharacterLattice.galoisRepresentation F K a.torus
    IsDualSplitting L.group P b j x s₀ → IsDualSplitting D.group P b j x sH →
    (∀ w t, s₀ w * j t * (s₀ w)⁻¹ = j (dualAct q ρY w t)) →
    (∀ w t, sH w * j t * (sH w)⁻¹ = j (dualAct q ρY w t)) →
    ∃ c : W → Multiplicative (a.lattice K) →* ℂˣ,
      (∀ w, sH w = j (c w) * s₀ w) ∧
      (∀ c', (∀ w, sH w = j (c' w) * s₀ w) → c' = c) ∧ IsDualCocycle q ρY c ∧
      ∀ (pair : (W → Multiplicative (a.lattice K) →* ℂˣ) → Lie.AffinePoints a.torus.toGrp F →* ℂˣ),
      IsTorusPairing q ρY pair →
      ∀ [IsAffineHom a.cover.X.hom] [LocallyOfFiniteType a.cover.X.hom]
        (d : GaloisPinningData F K a.cover) (sT : Multiplicative (a.lattice K) →* ℂˣ)
        (vF : AbsoluteValue F ℝ) (aData : splitCharacters F K a.torus → Kˣ)
        (χ : splitCharacters F K a.torus → Kˣ → ℂˣ) (χW : splitCharacters F K a.torus → W → ℂˣ),
      let dI := deltaI F K a d aData sT
      let dII := fun t => deltaIIOf K a.inclusion a.inclusion (𝟙 a.torus) aData χ t
      let dIII₁ := fun t => deltaIIIOne F K a (torusPoints F F a t) t sT
      let dIII₂ := fun t => deltaIIITwo D P b P b ρX ρY q pair t χW j x x s₀ sH
      let dIV := fun t => deltaIVOf K vF a.inclusion a.inclusion (𝟙 a.torus) t ^ placePower F
      let Δ := fun t => (dI : ℂ) * dII t * dIII₁ t * dIII₂ t * dIV t
      dI = 1 ∧ (∀ t, dII t = 1 ∧ dIII₁ t = 1 ∧ dIII₂ t = pair c t ∧ dIV t = 1 ∧
        Δ t = (pair c t : ℂ)) ∧ ∀ t t', Δ t / Δ t' = (pair c (t / t') : ℂ)

end Langlands.Endoscopy.TransferFactor.Arch
