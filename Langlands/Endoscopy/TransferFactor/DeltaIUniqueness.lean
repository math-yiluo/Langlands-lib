import Langlands.Endoscopy.TransferFactor.RelativeStatements

/-! # The value of `Δ_I` at admissible choices is unique

For admissible choices `c` (Langlands–Shelstad §3, quasi-split `G`), the term
`Δ_I(γ_H, γ_G) = ⟨λ(T_sc), s_T⟩` of LS §3.2 has exactly one value: `deltaI`, the value picked by
choice in `deltaZero`, equals every value satisfying `IsDeltaIValue` for the data of `c`.
-/

noncomputable section

set_option backward.isDefEq.respectTransparency false

open CategoryTheory AlgebraicGeometry Langlands.GroupScheme
open Langlands.Endoscopy.LocalDuality Langlands.Endoscopy.Data Langlands.Endoscopy.Parameter
open scoped CategoryTheory.MonObj

namespace Langlands.Endoscopy.TransferFactor

universe u

/-- Langlands–Shelstad §3.2 with Lemma 2.3.A, quasi-split `G`: for admissible choices `c` for
`(γ_H, γ_G)`, every value `v` of `Δ_I(γ_H, γ_G)` for the torus, `a`-data and `s_T` of `c` is the
factor `deltaI` used in `deltaZero`. -/
def DeltaIChoiceValueEqStatement : Prop :=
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
      ∀ v : ℂˣ,
      IsDeltaIValue F K (choiceWithTorus a₀ c.inclusion c.isMaximal) dsc c.aData c.sT v →
        deltaI F K (choiceWithTorus a₀ c.inclusion c.isMaximal) dsc c.aData c.sT = v

end Langlands.Endoscopy.TransferFactor
