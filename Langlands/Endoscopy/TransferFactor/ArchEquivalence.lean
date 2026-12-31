import Langlands.Endoscopy.TransferFactor.ArchFactors
import Langlands.Endoscopy.TransferFactor.ArchZExtension
import Langlands.Endoscopy.TransferFactor.WeilLSEquivalence
import Langlands.Endoscopy.TransferFactor.WeilPointTransport
import Langlands.Endoscopy.TransferFactor.WeilInnerEquivalence

/-! # Equivalence of transfer factors at infinite places -/

noncomputable section

set_option backward.isDefEq.respectTransparency false

open CategoryTheory AlgebraicGeometry Langlands.GroupScheme
open Langlands.Endoscopy.LocalDuality Langlands.Endoscopy.Data Langlands.Endoscopy.Parameter
open scoped CategoryTheory.MonObj

open Langlands.Endoscopy.TransferFactor.Weil

namespace Langlands.Endoscopy.TransferFactor.Arch.Weil

universe u

def LSPointEquivalenceStatement : Prop :=
  ∀ (F K : Type u) [Field F] [CharZero F] [Field K] [Algebra F K]
    [IsSepClosure F K]
    [Fact (Nonempty (F ≃+* ℝ) ∨ Nonempty (F ≃+* ℂ))]
    (W : Type u) [Group W] [TopologicalSpace W] (L : Generic.MatrixLGroup W)
    (D E : StandardEndoscopicDatum L) (q : W →* (K ≃ₐ[F] K))
    (G H J : GroupScheme (Spec (CommRingCat.of F))) [IsAffineHom G.X.hom]
    [IsAffineHom H.X.hom] [IsAffineHom J.X.hom]
    [LocallyOfFiniteType G.X.hom] [LocallyOfFiniteType H.X.hom] [LocallyOfFiniteType J.X.hom]
    (a₀ : AlgebraicFundamentalGroup.Choice F G) [IsAffineHom a₀.cover.X.hom]
    [LocallyOfFiniteType a₀.cover.X.hom] (dsc : GaloisPinningData F K a₀.cover)
    (dG : GaloisPinningData F K G) (dH : GaloisPinningData F K H) (dJ : GaloisPinningData F K J)
    (ℓ : cocharacterLattice dH.toSplitPinning.torus →+ cocharacterLattice dG.toSplitPinning.torus)
    (m : cocharacterLattice dJ.toSplitPinning.torus →+ cocharacterLattice dG.toSplitPinning.torus)
    (pair : TorusPairingFamily F K W) (art : Subgroup W → W → Kˣ)
    (jH : PinnedDualTorus dH →* ComplexGL L.n) (jJ : PinnedDualTorus dJ →* ComplexGL L.n)
    (s₀ sH : W → ComplexGL L.n) (v : AbsoluteValue F ℝ) (x : ComplexGL L.n) (α : H ≅ J),
    IsLSEquivalence D E x → IsPointTransport dG dH dJ ℓ m jH jJ x α →
    TransferFactor.Weil.IsQuasiSplitTransferData D q a₀ dsc dG dH ℓ pair art jH s₀ sH →
    (∀ (h : affinePoints H (CommAlgCat.of F F)) (g : affinePoints G (CommAlgCat.of F F))
        (c : QuasiSplitChoice F K L.untwisted G H) (b : QuasiSplitChoice F K L.untwisted G J),
      IsStronglyRegularPoint F K g →
      IsQuasiSplitChoice D q a₀ dsc dG dH ℓ pair art jH s₀ sH h g c →
      IsQuasiSplitChoice E q a₀ dsc dG dJ m pair art jJ (conjSection x s₀) (conjSection x sH)
        (affinePointsTarget H α.hom (CommAlgCat.of F F) h) g b →
      deltaZero D q a₀ dsc pair s₀ sH v g c =
        deltaZero E q a₀ dsc pair (conjSection x s₀) (conjSection x sH) v g b) ∧
    ∀ (G' : GroupScheme (Spec (CommRingCat.of F))) [IsAffineHom G'.X.hom]
      (ψ : affinePoints G' (CommAlgCat.of F K) ≃* affinePoints G (CommAlgCat.of F K))
      (u u' : (K ≃ₐ[F] K) → affinePoints a₀.cover (CommAlgCat.of F K)),
      IsBaseChangePointIso F K ψ →
      ∀ (h h' : affinePoints H (CommAlgCat.of F F))
        (g g' : affinePoints G' (CommAlgCat.of F F)) (r s : ℂ),
        IsStronglyRegularPoint F K g → IsStronglyRegularPoint F K g' →
        IsInnerFormRelativeFactorValue D q a₀ dsc dG dH ℓ pair art jH s₀ sH v ψ u h g h' g' r →
        IsInnerFormRelativeFactorValue E q a₀ dsc dG dJ m pair art jJ (conjSection x s₀)
          (conjSection x sH) v ψ u' (affinePointsTarget H α.hom (CommAlgCat.of F F) h) g
          (affinePointsTarget H α.hom (CommAlgCat.of F F) h') g' s → r = s

def LSZPointEquivalenceStatement : Prop :=
  ∀ (F K : Type u) [Field F] [CharZero F] [Field K] [Algebra F K]
    [IsSepClosure F K]
    [Fact (Nonempty (F ≃+* ℝ) ∨ Nonempty (F ≃+* ℂ))]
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
      z.IsArchRelativeFactorValue v h g h' g' r →
      w.IsArchRelativeFactorValue v (b h) g (b h') g' s → r = s

end Langlands.Endoscopy.TransferFactor.Arch.Weil
