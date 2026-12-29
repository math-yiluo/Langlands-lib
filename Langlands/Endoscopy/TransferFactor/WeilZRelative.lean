import Langlands.Endoscopy.TransferFactor.WeilZExtension

/-! # Relative factor laws after a simultaneous z-extension -/

noncomputable section

set_option backward.isDefEq.respectTransparency false

open CategoryTheory AlgebraicGeometry Langlands.GroupScheme
open Langlands.Endoscopy.Data
open scoped CategoryTheory.MonObj

namespace Langlands.Endoscopy.TransferFactor.Weil

universe u

/-- With the auxiliary endoscopic lift fixed, the relative factor of LS §4.4
is single-valued and satisfies the cocycle relation of Lemma 4.1.A. -/
def ZRelativeFactorStatement : Prop :=
  ∀ (F K : Type u) [Field F] [CharZero F] [Field K] [Algebra F K]
    [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] [IsSepClosure F K]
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
      (r s : ℂ), z.IsRelativeFactorValue v h g h' g' r →
      z.IsRelativeFactorValue v h g h' g' s → r = s) ∧
    (∀ (h₁ h₂ h₃ : affinePoints H₁ (CommAlgCat.of F F))
      (g₁ g₂ g₃ : affinePoints G' (CommAlgCat.of F F)) (r₁₂ r₂₃ r₁₃ : ℂ),
      z.IsRelativeFactorValue v h₁ g₁ h₂ g₂ r₁₂ →
      z.IsRelativeFactorValue v h₂ g₂ h₃ g₃ r₂₃ →
      z.IsRelativeFactorValue v h₁ g₁ h₃ g₃ r₁₃ → r₁₂ * r₂₃ = r₁₃)

end Langlands.Endoscopy.TransferFactor.Weil
