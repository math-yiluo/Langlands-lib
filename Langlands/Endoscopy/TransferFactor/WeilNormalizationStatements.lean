import Langlands.Endoscopy.TransferFactor.WeilRelativeStatements
import Langlands.Endoscopy.TransferFactor.NormalizationStatements

/-! # Comparison of transfer factor normalizations on the Weil domain

The statement uses `Weil.IsQuasiSplitTransferData` and the unchanged transfer factor formulas.
-/

noncomputable section

set_option backward.isDefEq.respectTransparency false

open CategoryTheory AlgebraicGeometry Langlands.GroupScheme
open Langlands.Endoscopy.LocalDuality Langlands.Endoscopy.Data Langlands.Endoscopy.Parameter
open scoped CategoryTheory.MonObj

namespace Langlands.Endoscopy.TransferFactor.Weil

universe u

/-- The term `Δ_III₂,D` of Kottwitz–Shelstad 2012, (5.1.2), compared with the Langlands–Shelstad
terms, for standard endoscopy and quasi-split `G`. Fix a strongly regular `γ_G` and admissible
choices `c` such that the choices `c.invChi`, with the χ-data `χ⁻¹`, are admissible too. Then
`Δ_II Δ_III₂,D = (Δ_II Δ_III₂)⁻¹`, and hence `Δ_{D,0} = Δ_I Δ_II⁻¹ Δ_III₁ Δ_III₂⁻¹ Δ_IV`. -/
def DeltaIIITwoDComparisonStatement : Prop :=
  ∀ (F K : Type u) [Field F] [Field K] [Algebra F K] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [IsSepClosure F K]
    (W : Type u) [Group W] [TopologicalSpace W] (L : TwistedMatrixLGroup W)
    (aL : W → ComplexGL L.n) (D : EndoscopicDatum L aL) (q : W →* (K ≃ₐ[F] K))
    (G H : GroupScheme (Spec (CommRingCat.of F))) [IsAffineHom G.X.hom] [IsAffineHom H.X.hom]
    [LocallyOfFiniteType G.X.hom] [LocallyOfFiniteType H.X.hom]
    (a₀ : AlgebraicFundamentalGroup.Choice F G) [IsAffineHom a₀.cover.X.hom]
    [LocallyOfFiniteType a₀.cover.X.hom] (dsc : GaloisPinningData F K a₀.cover)
    (dG : GaloisPinningData F K G) (dH : GaloisPinningData F K H)
    (ℓ : cocharacterLattice dH.toSplitPinning.torus →+
      cocharacterLattice dG.toSplitPinning.torus)
    (pair : TorusPairingFamily F K W) (art : Subgroup W → W → Kˣ)
    (jH : PinnedDualTorus dH →* ComplexGL L.n) (s₀ sH : W → ComplexGL L.n),
    Weil.IsQuasiSplitTransferData D q a₀ dsc dG dH ℓ pair art jH s₀ sH →
    ∀ (γH : affinePoints H (CommAlgCat.of F F)) (γG : affinePoints G (CommAlgCat.of F F))
      (c : QuasiSplitChoice F K L G H),
      IsStronglyRegularPoint F K γG →
      IsQuasiSplitChoice D q a₀ dsc dG dH ℓ pair art jH s₀ sH γH γG c →
      IsQuasiSplitChoice D q a₀ dsc dG dH ℓ pair art jH s₀ sH γH γG c.invChi →
      choiceDeltaII c * (deltaIIITwoD D q pair s₀ sH c : ℂ) *
          (choiceDeltaII c * choiceDeltaIIITwo D q pair s₀ sH c) = 1

/-- The factor `Δ'_0` of Kottwitz–Shelstad 2012, §5.5, compared with the Langlands–Shelstad terms,
for standard endoscopy and quasi-split `G`. In that case `Δ'_0` is `Δ_0` of the datum
`D' = (H, s⁻¹, ξ)` (`IsInverseDatum`). At a strongly regular `γ_G`, let `c` be admissible choices
for `D` and `c'` admissible choices for `D'`. Then `Δ_0` of `D'` at `c'` is
`Δ_I⁻¹ Δ_II Δ_III₁⁻¹ Δ_III₂ Δ_IV`, the terms taken for `D` at `c`. -/
def DeltaZeroInverseDatumStatement : Prop :=
  ∀ (F K : Type u) [Field F] [Field K] [Algebra F K] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [IsSepClosure F K]
    (W : Type u) [Group W] [TopologicalSpace W] (L : TwistedMatrixLGroup W)
    (aL : W → ComplexGL L.n) (D D' : EndoscopicDatum L aL) (q : W →* (K ≃ₐ[F] K))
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
    IsInverseDatum D D' →
    Weil.IsQuasiSplitTransferData D q a₀ dsc dG dH ℓ pair art jH s₀ sH →
    ∀ (γH : affinePoints H (CommAlgCat.of F F)) (γG : affinePoints G (CommAlgCat.of F F))
      (c c' : QuasiSplitChoice F K L G H),
      IsStronglyRegularPoint F K γG →
      IsQuasiSplitChoice D q a₀ dsc dG dH ℓ pair art jH s₀ sH γH γG c →
      IsQuasiSplitChoice D' q a₀ dsc dG dH ℓ pair art jH s₀ sH γH γG c' →
      deltaZero D' q a₀ dsc pair s₀ sH v γG c' =
        (choiceDeltaI a₀ dsc c)⁻¹ * choiceDeltaII c * (choiceDeltaIIIOne a₀ γG c)⁻¹ *
          choiceDeltaIIITwo D q pair s₀ sH c * choiceDeltaIV v c

/-- The two variants of Kottwitz–Shelstad 2012 compared, for standard endoscopy and quasi-split
`G`: with `D'` the datum `(H, s⁻¹, ξ)`, at a strongly regular `γ_G`,
`Δ_{D,0}(γ_H, γ_G) Δ'_0(γ_H, γ_G) = Δ_IV(γ_H, γ_G)²` for admissible choices `c` for `D` (with
`c.invChi` admissible) and `c'` for `D'`. -/
def DeltaZeroDPrimeProductStatement : Prop :=
  ∀ (F K : Type u) [Field F] [Field K] [Algebra F K] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [IsSepClosure F K]
    (W : Type u) [Group W] [TopologicalSpace W] (L : TwistedMatrixLGroup W)
    (aL : W → ComplexGL L.n) (D D' : EndoscopicDatum L aL) (q : W →* (K ≃ₐ[F] K))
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
    IsInverseDatum D D' →
    Weil.IsQuasiSplitTransferData D q a₀ dsc dG dH ℓ pair art jH s₀ sH →
    ∀ (γH : affinePoints H (CommAlgCat.of F F)) (γG : affinePoints G (CommAlgCat.of F F))
      (c c' : QuasiSplitChoice F K L G H),
      IsStronglyRegularPoint F K γG →
      IsQuasiSplitChoice D q a₀ dsc dG dH ℓ pair art jH s₀ sH γH γG c →
      IsQuasiSplitChoice D q a₀ dsc dG dH ℓ pair art jH s₀ sH γH γG c.invChi →
      IsQuasiSplitChoice D' q a₀ dsc dG dH ℓ pair art jH s₀ sH γH γG c' →
      deltaZeroD D q a₀ dsc pair s₀ sH v γG c * deltaZero D' q a₀ dsc pair s₀ sH v γG c' =
        choiceDeltaIV v c ^ 2

end Langlands.Endoscopy.TransferFactor.Weil
