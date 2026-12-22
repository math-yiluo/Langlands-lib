import Langlands.Endoscopy.TransferFactor.ADataChange
import Langlands.Endoscopy.TransferFactor.DeltaIUniqueness

/-! # The change of `a`-data for the values of `Δ_I` (statements)

Langlands–Shelstad, *On the definition of transfer factors*, Lemma 3.2.C with Lemma 3.2.D: when
the `a`-data `{a_α}` are replaced by `{a'_α}`, the splitting invariant changes by the class of a
cocycle built from `b_α = a'_α / a_α`, and its Tate–Nakayama pairing with `s_T` multiplies `Δ_I`
by `∏ χ_α(b_α)`, the product over representatives of the symmetric Galois orbits of roots outside
`H`. This module states that computation for the values `IsDeltaIValue` of `Δ_I`
(`DeltaIValueADataChangeStatement`), and that together with the uniqueness of the value
(`DeltaIChoiceValueEqStatement`) it gives the change of the function `deltaI`
(`DeltaIADataChangeStatement`).
-/

noncomputable section

set_option backward.isDefEq.respectTransparency false

open CategoryTheory AlgebraicGeometry Langlands.GroupScheme
open Langlands.Endoscopy.LocalDuality Langlands.Endoscopy.Data Langlands.Endoscopy.Parameter
open scoped CategoryTheory.MonObj

namespace Langlands.Endoscopy.TransferFactor

universe u

/-- The change of the values of `Δ_I` under a change of `a`-data (Langlands–Shelstad, Lemma 3.2.C
with the computation of Lemma 3.2.D), for quasi-split `G`: if the choices `c` and the choices
obtained from `c` by replacing the `a`-data `c.aData` by `aData` are both admissible for
`(γ_H, γ_G)`, then every value `v` of `Δ_I` for `c.aData` (`IsDeltaIValue`) gives the value
`v * ∏ χ_α(aData_α / c.aData_α)` for `aData`, the product over the symmetric Galois orbits of
roots of `T` outside `H` (`aDataChangeFactor`), with the χ-data `c.chi`. -/
def DeltaIValueADataChangeStatement : Prop :=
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
      (c : QuasiSplitChoice F K L G H) (aData : splitCharacters F K c.torus → Kˣ),
      IsStronglyRegularPoint F K γG →
      IsQuasiSplitChoice D q a₀ dsc dG dH ℓ pair art jH s₀ sH γH γG c →
      IsQuasiSplitChoice D q a₀ dsc dG dH ℓ pair art jH s₀ sH γH γG { c with aData := aData } →
      ∀ v : ℂˣ,
        IsDeltaIValue F K (choiceWithTorus a₀ c.inclusion c.isMaximal) dsc c.aData c.sT v →
        IsDeltaIValue F K (choiceWithTorus a₀ c.inclusion c.isMaximal) dsc aData c.sT
          (v * aDataChangeFactor (characterLattice.galoisRepresentation F K c.torus)
            (rootFinset K c.inclusion) (rootFinsetFrom K c.inclusion c.inclusionH c.embedding)
            c.chi c.aData aData)

/-- The change of the values of `Δ_I` (`DeltaIValueADataChangeStatement`) and the uniqueness of
the value of `Δ_I` (`DeltaIChoiceValueEqStatement`) give the change of `deltaI` under a change of
`a`-data (`DeltaIADataChangeStatement`, Langlands–Shelstad Lemma 3.2.C). -/
def DeltaIADataChangeFromValueStatement : Prop :=
  DeltaIChoiceValueEqStatement.{u} → DeltaIValueADataChangeStatement.{u} →
    DeltaIADataChangeStatement.{u}

end Langlands.Endoscopy.TransferFactor
