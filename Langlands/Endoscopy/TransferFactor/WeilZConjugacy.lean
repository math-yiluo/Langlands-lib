import Langlands.Endoscopy.TransferFactor.WeilZExtension

/-! # Stable and rational conjugacy after a simultaneous z-extension -/

noncomputable section

set_option backward.isDefEq.respectTransparency false

open CategoryTheory AlgebraicGeometry Langlands.GroupScheme
open Langlands.Endoscopy.Data
open scoped CategoryTheory.MonObj

namespace Langlands.Endoscopy.TransferFactor.Weil

universe u

/-- The first pair in the relative factor of LS §4.4 may be replaced by
one in the same stable class in `H₁` and the same rational class in `G'`,
with the lifted datum and reference pair fixed (LS Lemma 4.1.C). -/
def ZConjugacyStatement : Prop :=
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
    ∀ (h h₁ h' : affinePoints H₁ (CommAlgCat.of F F))
      (g g₁ g' : affinePoints G' (CommAlgCat.of F F)) (r r₁ : ℂ),
      (∃ a : affinePoints H₁ (CommAlgCat.of F K),
        GaloisPoint.extend F K H₁ h₁ = a * GaloisPoint.extend F K H₁ h * a⁻¹) →
      (∃ b : affinePoints G' (CommAlgCat.of F F), g₁ = b * g * b⁻¹) →
      z.IsRelativeFactorValue v h g h' g' r →
      z.IsRelativeFactorValue v h₁ g₁ h' g' r₁ → r = r₁

end Langlands.Endoscopy.TransferFactor.Weil
