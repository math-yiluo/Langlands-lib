import Langlands.Endoscopy.TransferFactor.WeilRelativeStatements

/-! # Conjugacy invariance of the quasi-split transfer factor for ordinary local data -/

noncomputable section

set_option backward.isDefEq.respectTransparency false

open CategoryTheory AlgebraicGeometry Langlands.GroupScheme
open Langlands.Endoscopy.LocalDuality Langlands.Endoscopy.Data Langlands.Endoscopy.Parameter
open scoped CategoryTheory.MonObj

namespace Langlands.Endoscopy.TransferFactor.Weil

universe u

/-- Langlands–Shelstad, Lemma 4.1.C in the quasi-split case, with the ordinary local
condition of §1.2(iv)(a). For strongly regular `γG`, the value of `deltaZero` depends only
on the `H(K)`-conjugacy class of `γH` and the `G(F)`-conjugacy class of `γG`. -/
def LocalDeltaZeroConjugacyStatement : Prop :=
  ∀ (F K : Type u) [Field F] [Field K] [Algebra F K] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [IsSepClosure F K]
    (W : Type u) [Group W] [TopologicalSpace W] (L : Generic.MatrixLGroup W)
    (D : StandardEndoscopicDatum L) (q : W →* (K ≃ₐ[F] K))
    (G H : GroupScheme (Spec (CommRingCat.of F))) [IsAffineHom G.X.hom] [IsAffineHom H.X.hom]
    [LocallyOfFiniteType G.X.hom] [LocallyOfFiniteType H.X.hom]
    (a₀ : AlgebraicFundamentalGroup.Choice F G) [IsAffineHom a₀.cover.X.hom]
    [LocallyOfFiniteType a₀.cover.X.hom] (dsc : GaloisPinningData F K a₀.cover)
    (dG : GaloisPinningData F K G) (dH : GaloisPinningData F K H)
    (ℓ : cocharacterLattice dH.toSplitPinning.torus →+
      cocharacterLattice dG.toSplitPinning.torus)
    (pair : TorusPairingFamily F K W) (art : Subgroup W → W → Kˣ)
    (jH : PinnedDualTorus dH →* ComplexGL L.n) (s₀ sH : W → ComplexGL L.n)
    (v : AbsoluteValue F ℝ),
    Weil.IsQuasiSplitTransferData D q a₀ dsc dG dH ℓ pair art jH s₀ sH →
    ∀ (γH γH' : affinePoints H (CommAlgCat.of F F)) (γG γG' : affinePoints G (CommAlgCat.of F F))
      (c c' : QuasiSplitChoice F K L.untwisted G H),
      IsStronglyRegularPoint F K γG →
      (∃ h : affinePoints H (CommAlgCat.of F K),
        GaloisPoint.extend F K H γH' = h * GaloisPoint.extend F K H γH * h⁻¹) →
      (∃ g : affinePoints G (CommAlgCat.of F F), γG' = g * γG * g⁻¹) →
      IsQuasiSplitChoice D q a₀ dsc dG dH ℓ pair art jH s₀ sH γH γG c →
      IsQuasiSplitChoice D q a₀ dsc dG dH ℓ pair art jH s₀ sH γH' γG' c' →
      deltaZero D q a₀ dsc pair s₀ sH v γG c = deltaZero D q a₀ dsc pair s₀ sH v γG' c'

end Langlands.Endoscopy.TransferFactor.Weil
