import Langlands.Endoscopy.TransferFactor.Whittaker

/-! # The variants `Δ_D` and `Δ'` in terms of the Langlands–Shelstad terms (statements)

For standard endoscopy and quasi-split `G`, Kottwitz–Shelstad, *On splitting invariants and sign
conventions in endoscopic transfer* (2012), §§5.1 and 5.5, introduce the factors
`Δ_{D,0} = Δ_I Δ_II Δ_III₁ Δ_III₂,D Δ_IV` and `Δ'_0`, the factor `Δ_0` of the datum
`(H, s⁻¹, ξ)`. This module states how both are expressed through the five terms of
Langlands–Shelstad for the datum `(H, s, ξ)`:

* `Δ_II Δ_III₂,D = (Δ_II Δ_III₂)⁻¹`, so that `Δ_{D,0} = Δ_I Δ_II⁻¹ Δ_III₁ Δ_III₂⁻¹ Δ_IV`;
* `Δ'_0 = Δ_I⁻¹ Δ_II Δ_III₁⁻¹ Δ_III₂ Δ_IV`;
* `Δ_{D,0} Δ'_0 = Δ_IV²`.
-/

noncomputable section

set_option backward.isDefEq.respectTransparency false

open CategoryTheory AlgebraicGeometry Langlands.GroupScheme
open Langlands.Endoscopy.LocalDuality Langlands.Endoscopy.Data Langlands.Endoscopy.Parameter
open scoped CategoryTheory.MonObj

namespace Langlands.Endoscopy.TransferFactor

universe u

section Terms

variable {F K : Type u} [Field F] [Field K] [Algebra F K] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [IsSepClosure F K]
  {W : Type u} [Group W] [TopologicalSpace W] {L : TwistedMatrixLGroup W}
  {aL : W → ComplexGL L.n}
  {G H : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom] [IsAffineHom H.X.hom]
  [LocallyOfFiniteType G.X.hom] [LocallyOfFiniteType H.X.hom]

/-- The term `Δ_I` of `deltaZero` for the choices `c` (Langlands–Shelstad (3.2)). -/
def choiceDeltaI (a₀ : AlgebraicFundamentalGroup.Choice F G) [IsAffineHom a₀.cover.X.hom]
    [LocallyOfFiniteType a₀.cover.X.hom] (dsc : GaloisPinningData F K a₀.cover)
    (c : QuasiSplitChoice F K L G H) : ℂ :=
  (deltaI F K (choiceWithTorus a₀ c.inclusion c.isMaximal) dsc c.aData c.sT : ℂ)

/-- The term `Δ_II` of `deltaZero` for the choices `c` (Langlands–Shelstad (3.3)). -/
def choiceDeltaII (c : QuasiSplitChoice F K L G H) : ℂ :=
  deltaIIOf K c.inclusion c.inclusionH c.embedding c.aData c.chi c.point

/-- The term `Δ_III₁` of `deltaZero` for the choices `c` at `γ_G` (Langlands–Shelstad (3.4)). -/
def choiceDeltaIIIOne (a₀ : AlgebraicFundamentalGroup.Choice F G) [IsAffineHom a₀.cover.X.hom]
    [LocallyOfFiniteType a₀.cover.X.hom] (γG : affinePoints G (CommAlgCat.of F F))
    (c : QuasiSplitChoice F K L G H) : ℂ :=
  (deltaIIIOne F K (choiceWithTorus a₀ c.inclusion c.isMaximal) γG c.image c.sT : ℂ)

/-- The term `Δ_III₂` of `deltaZero` for the choices `c` (Langlands–Shelstad (3.5)). -/
def choiceDeltaIIITwo (D : EndoscopicDatum L aL) (q : W →* (K ≃ₐ[F] K))
    (pair : TorusPairingFamily F K W) (s₀ sH : W → ComplexGL L.n)
    (c : QuasiSplitChoice F K L G H) : ℂ :=
  (deltaIIITwo D c.rootDatum c.base c.rootDatumH c.baseH
    (characterLattice.galoisRepresentation F K c.torus)
    (cocharacterLattice.galoisRepresentation F K c.torus) q (pair c.torus)
    (Abelianization.of c.image) c.weilChi c.dualTorus c.rootHom c.rootHomH s₀ sH : ℂ)

/-- The term `Δ_IV` of `deltaZero` for the choices `c` (Langlands–Shelstad (3.6)). -/
def choiceDeltaIV (v : AbsoluteValue F ℝ) (c : QuasiSplitChoice F K L G H) : ℂ :=
  (deltaIVOf K v c.inclusion c.inclusionH c.embedding c.point : ℂ)

end Terms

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
    IsQuasiSplitTransferData D q a₀ dsc dG dH ℓ pair art jH s₀ sH →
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
    IsQuasiSplitTransferData D q a₀ dsc dG dH ℓ pair art jH s₀ sH →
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
    IsQuasiSplitTransferData D q a₀ dsc dG dH ℓ pair art jH s₀ sH →
    ∀ (γH : affinePoints H (CommAlgCat.of F F)) (γG : affinePoints G (CommAlgCat.of F F))
      (c c' : QuasiSplitChoice F K L G H),
      IsStronglyRegularPoint F K γG →
      IsQuasiSplitChoice D q a₀ dsc dG dH ℓ pair art jH s₀ sH γH γG c →
      IsQuasiSplitChoice D q a₀ dsc dG dH ℓ pair art jH s₀ sH γH γG c.invChi →
      IsQuasiSplitChoice D' q a₀ dsc dG dH ℓ pair art jH s₀ sH γH γG c' →
      deltaZeroD D q a₀ dsc pair s₀ sH v γG c * deltaZero D' q a₀ dsc pair s₀ sH v γG c' =
        choiceDeltaIV v c ^ 2

end Langlands.Endoscopy.TransferFactor
