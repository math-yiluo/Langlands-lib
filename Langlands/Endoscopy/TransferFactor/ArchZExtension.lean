import Langlands.Endoscopy.TransferFactor.ArchFactors
import Langlands.Endoscopy.TransferFactor.WeilZExtension

/-! # Transfer via a simultaneous z-extension at infinite places -/

noncomputable section

set_option backward.isDefEq.respectTransparency false

open CategoryTheory AlgebraicGeometry Langlands.GroupScheme
open Langlands.Endoscopy.LocalDuality Langlands.Endoscopy.Data Langlands.Endoscopy.Parameter
open scoped CategoryTheory.MonObj

namespace Langlands.Endoscopy.TransferFactor.Weil.ZTransferData

universe u

variable {F K : Type u} [Field F] [Field K] [Algebra F K]

variable [IsSepClosure F K]
  {W : Type u} [Group W] [TopologicalSpace W] {L L₁ : Generic.MatrixLGroup W}
  (D : StandardEndoscopicDatum L) (D₁ : StandardEndoscopicDatum L₁)
  (q : W →* (K ≃ₐ[F] K))
  (G G' H G₁ G₁' H₁ : GroupScheme (Spec (CommRingCat.of F)))
  [IsAffineHom G.X.hom] [IsAffineHom G'.X.hom] [IsAffineHom H.X.hom]
  [IsAffineHom G₁.X.hom] [IsAffineHom G₁'.X.hom] [IsAffineHom H₁.X.hom]
  [LocallyOfFiniteType G.X.hom] [LocallyOfFiniteType H.X.hom]
  [LocallyOfFiniteType G₁.X.hom] [LocallyOfFiniteType H₁.X.hom]
  (a₁ : AlgebraicFundamentalGroup.Choice F G₁) [IsAffineHom a₁.cover.X.hom]
  [LocallyOfFiniteType a₁.cover.X.hom]

variable {D D₁ q G G' H G₁ G₁' H₁ a₁} (z : ZTransferData D D₁ q G G' H G₁ G₁' H₁ a₁)

/-- Relative factor at an infinite place using the section on the lifted datum. -/
def IsArchRelativeFactorValue (v : AbsoluteValue F ℝ)
    (h : affinePoints H₁ (CommAlgCat.of F F)) (g : affinePoints G' (CommAlgCat.of F F))
    (h' : affinePoints H₁ (CommAlgCat.of F F)) (g' : affinePoints G' (CommAlgCat.of F F))
    (r : ℂ) : Prop :=
  z.IsStronglyGRegular h ∧ z.IsStronglyGRegular h' ∧
  IsStronglyRegularPoint F K g ∧ IsStronglyRegularPoint F K g' ∧
  ∃ x', z.IsImageLift h' g' x' ∧
    ((∃ x, z.IsImageLift h g x ∧ ∃ u,
      Arch.IsInnerFormRelativeFactorValue D₁ q a₁ z.dsc z.dG₁ z.dH₁ z.ℓ₁ z.pair z.art z.jH₁
        z.sG₁ z.sH₁ v z.ψ₁ u h x h' x' r) ∨
    (¬z.Matches h g ∧ r = 0))

end Langlands.Endoscopy.TransferFactor.Weil.ZTransferData

open Langlands.Endoscopy.TransferFactor.Weil (ZTransferData)

namespace Langlands.Endoscopy.TransferFactor.Arch.Weil

universe u

def ZRelativeFactorStatement : Prop :=
  ∀ (F K : Type u) [Field F] [CharZero F] [Field K] [Algebra F K]
    [IsSepClosure F K]
    [Fact (Nonempty (F ≃+* ℝ) ∨ Nonempty (F ≃+* ℂ))]
    (W : Type u) [Group W] [TopologicalSpace W] (L L₁ : Generic.MatrixLGroup W)
    (D : StandardEndoscopicDatum L) (D₁ : StandardEndoscopicDatum L₁)
    (q : W →* (K ≃ₐ[F] K)) (G G' H G₁ G₁' H₁ : GroupScheme (Spec (CommRingCat.of F)))
    [IsAffineHom G.X.hom] [IsAffineHom G'.X.hom] [IsAffineHom H.X.hom]
    [IsAffineHom G₁.X.hom] [IsAffineHom G₁'.X.hom] [IsAffineHom H₁.X.hom]
    [LocallyOfFiniteType G.X.hom] [LocallyOfFiniteType H.X.hom]
    [LocallyOfFiniteType G₁.X.hom] [LocallyOfFiniteType H₁.X.hom]
    (a₁ : AlgebraicFundamentalGroup.Choice F G₁) [IsAffineHom a₁.cover.X.hom]
    [LocallyOfFiniteType a₁.cover.X.hom]
    (z : ZTransferData D D₁ q G G' H G₁ G₁' H₁ a₁) (v : AbsoluteValue F ℝ),
    (∀ (h h' : affinePoints H₁ (CommAlgCat.of F F)) (g g' : affinePoints G' (CommAlgCat.of F F))
      (r s : ℂ), z.IsArchRelativeFactorValue v h g h' g' r →
      z.IsArchRelativeFactorValue v h g h' g' s → r = s) ∧
    (∀ (h₁ h₂ h₃ : affinePoints H₁ (CommAlgCat.of F F))
      (g₁ g₂ g₃ : affinePoints G' (CommAlgCat.of F F)) (r₁₂ r₂₃ r₁₃ : ℂ),
      z.IsArchRelativeFactorValue v h₁ g₁ h₂ g₂ r₁₂ →
      z.IsArchRelativeFactorValue v h₂ g₂ h₃ g₃ r₂₃ →
      z.IsArchRelativeFactorValue v h₁ g₁ h₃ g₃ r₁₃ → r₁₂ * r₂₃ = r₁₃)

def ZConjugacyStatement : Prop :=
  ∀ (F K : Type u) [Field F] [CharZero F] [Field K] [Algebra F K]
    [IsSepClosure F K]
    [Fact (Nonempty (F ≃+* ℝ) ∨ Nonempty (F ≃+* ℂ))]
    (W : Type u) [Group W] [TopologicalSpace W] (L L₁ : Generic.MatrixLGroup W)
    (D : StandardEndoscopicDatum L) (D₁ : StandardEndoscopicDatum L₁)
    (q : W →* (K ≃ₐ[F] K)) (G G' H G₁ G₁' H₁ : GroupScheme (Spec (CommRingCat.of F)))
    [IsAffineHom G.X.hom] [IsAffineHom G'.X.hom] [IsAffineHom H.X.hom]
    [IsAffineHom G₁.X.hom] [IsAffineHom G₁'.X.hom] [IsAffineHom H₁.X.hom]
    [LocallyOfFiniteType G.X.hom] [LocallyOfFiniteType H.X.hom]
    [LocallyOfFiniteType G₁.X.hom] [LocallyOfFiniteType H₁.X.hom]
    (a₁ : AlgebraicFundamentalGroup.Choice F G₁) [IsAffineHom a₁.cover.X.hom]
    [LocallyOfFiniteType a₁.cover.X.hom]
    (z : ZTransferData D D₁ q G G' H G₁ G₁' H₁ a₁) (v : AbsoluteValue F ℝ),
    ∀ (h h₁ h' : affinePoints H₁ (CommAlgCat.of F F))
      (g g₁ g' : affinePoints G' (CommAlgCat.of F F)) (r r₁ : ℂ),
      (∃ a : affinePoints H₁ (CommAlgCat.of F K),
        GaloisPoint.extend F K H₁ h₁ = a * GaloisPoint.extend F K H₁ h * a⁻¹) →
      (∃ b : affinePoints G' (CommAlgCat.of F F), g₁ = b * g * b⁻¹) →
      z.IsArchRelativeFactorValue v h g h' g' r →
      z.IsArchRelativeFactorValue v h₁ g₁ h' g' r₁ → r = r₁

end Langlands.Endoscopy.TransferFactor.Arch.Weil
