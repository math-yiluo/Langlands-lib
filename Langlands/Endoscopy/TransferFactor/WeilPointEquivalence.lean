import Langlands.Endoscopy.TransferFactor.WeilPointTransport
import Langlands.Endoscopy.TransferFactor.WeilInnerEquivalence

/-! # Transfer factors at corresponding endoscopic points -/

open CategoryTheory AlgebraicGeometry Langlands.GroupScheme
open Langlands.Endoscopy.LocalDuality Langlands.Endoscopy.Data Langlands.Endoscopy.Parameter
open scoped CategoryTheory.MonObj

namespace Langlands.Endoscopy.TransferFactor.Weil

universe u

/-- Equivalence in the ordinary matrix model, with the change of rational
endoscopic points induced by the group isomorphism of Langlands–Shelstad
§1.2. For a self-equivalence this compares the two evaluations under the
action of the corresponding automorphism of the endoscopic group. -/
def PointEquivalenceStatement : Prop :=
  ∀ (F K : Type u) [Field F] [CharZero F] [Field K] [Algebra F K]
    [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] [IsSepClosure F K]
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
    D.IsEquivalence E x → IsPointTransport dG dH dJ ℓ m jH jJ x α →
    IsQuasiSplitTransferData D q a₀ dsc dG dH ℓ pair art jH s₀ sH →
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

end Langlands.Endoscopy.TransferFactor.Weil
