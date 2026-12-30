import Langlands.Endoscopy.TransferFactor.WeilLSEquivalence
import Langlands.Endoscopy.TransferFactor.WeilZExtension
import Langlands.Endoscopy.TransferFactor.WeilPointTransport

/-! # Transfer via a simultaneous z-extension with the Langlands–Shelstad multiplier -/

open CategoryTheory AlgebraicGeometry Langlands.GroupScheme
open Langlands.Endoscopy.Data Langlands.Endoscopy.Parameter
open scoped CategoryTheory.MonObj

namespace Langlands.Endoscopy.TransferFactor.Weil

universe u

/-- Relative transfer via compatible simultaneous z-extensions for ordinary
equivalence with the full multiplier subgroup of LS §1.2(iii) at both levels. -/
def LSZPointEquivalenceStatement : Prop :=
  ∀ (F K : Type u) [Field F] [CharZero F] [Field K] [Algebra F K]
    [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] [IsSepClosure F K]
    (W : Type u) [Group W] [TopologicalSpace W] (L L₁ : Generic.MatrixLGroup W)
    (D E : StandardEndoscopicDatum L) (D₁ E₁ : StandardEndoscopicDatum L₁)
    (q : W →* (K ≃ₐ[F] K)) (G G' H J G₁ G₁' H₁ J₁ : GroupScheme (Spec (CommRingCat.of F)))
    [IsAffineHom G.X.hom] [IsAffineHom G'.X.hom] [IsAffineHom H.X.hom] [IsAffineHom J.X.hom]
    [IsAffineHom G₁.X.hom] [IsAffineHom G₁'.X.hom] [IsAffineHom H₁.X.hom] [IsAffineHom J₁.X.hom]
    [LocallyOfFiniteType G.X.hom] [LocallyOfFiniteType H.X.hom] [LocallyOfFiniteType J.X.hom]
    [LocallyOfFiniteType G₁.X.hom] [LocallyOfFiniteType H₁.X.hom] [LocallyOfFiniteType J₁.X.hom]
    (a₁ : AlgebraicFundamentalGroup.Choice F G₁) [IsAffineHom a₁.cover.X.hom]
    [LocallyOfFiniteType a₁.cover.X.hom]
    (z : ZTransferData D D₁ q G G' H G₁ G₁' H₁ a₁)
    (w : ZTransferData E E₁ q G G' J G₁ G₁' J₁ a₁)
    (v : AbsoluteValue F ℝ) (x : ComplexGL L.n) (y : ComplexGL L₁.n)
    (α : H ≅ J) (β : H₁ ≅ J₁)
    (m : cocharacterLattice w.dH.toSplitPinning.torus →+ cocharacterLattice z.dG.toSplitPinning.torus)
    (m₁ : cocharacterLattice w.dH₁.toSplitPinning.torus →+
      cocharacterLattice z.dG₁.toSplitPinning.torus),
    IsLSEquivalence D E x → IsLSEquivalence D₁ E₁ y →
    (∃ t : L.group, t.val = (x, 1) ∧ (z.e t).val = (y, 1)) →
    w.p' = z.p' → β.hom ≫ w.pH = z.pH ≫ α.hom → w.ψ₁ = z.ψ₁ →
    w.dsc = z.dsc → w.dG = z.dG → w.dG₁ = z.dG₁ → HEq w.ℓ m → HEq w.ℓ₁ m₁ →
    IsPointTransport z.dG z.dH w.dH z.ℓ m z.jH w.jH x α →
    IsPointTransport z.dG₁ z.dH₁ w.dH₁ z.ℓ₁ m₁ z.jH₁ w.jH₁ y β →
    w.pair = z.pair → w.art = z.art →
    w.sG₁ = conjSection y z.sG₁ → w.sH₁ = conjSection y z.sH₁ →
    let b := affinePointsTarget H₁ β.hom (CommAlgCat.of F F)
    (∀ h, w.IsStronglyGRegular (b h) ↔ z.IsStronglyGRegular h) ∧
    (∀ h g t, w.IsImageLift (b h) g t ↔ z.IsImageLift h g t) ∧
    ∀ (h h' : affinePoints H₁ (CommAlgCat.of F F))
      (g g' : affinePoints G' (CommAlgCat.of F F)) (r s : ℂ),
      z.IsRelativeFactorValue v h g h' g' r →
      w.IsRelativeFactorValue v (b h) g (b h') g' s → r = s

end Langlands.Endoscopy.TransferFactor.Weil
