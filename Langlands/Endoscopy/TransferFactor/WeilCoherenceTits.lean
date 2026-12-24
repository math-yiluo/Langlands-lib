import Langlands.Endoscopy.TransferFactor.WeilRelativeSteps
import Langlands.Endoscopy.TransferFactor.ChiEmbeddingConjugacy
import Langlands.Endoscopy.TransferFactor.DualTitsCocycle

/-! # The coherence of the χ-data embeddings at admissible choices from Tits facts, with a
Weil-type group

For the data of `Weil.IsQuasiSplitTransferData` and admissible choices `c` for `(γ_H, γ_G)`, the
χ-data embeddings of Langlands–Shelstad §2.6 are built from the Γ-splittings
`(c.base, c.dualTorus, c.rootHom, s₀)` of `ᴸG = L.group` and
`(c.baseH, c.dualTorus, c.rootHomH, sH)` of `𝓗 = D.group`. This file states:

* `Weil.DeltaIIITwoChoiceTitsStatement`: on both sides the root pairing is reduced and the dual
  Tits representatives of the splitting behave as in a connected reductive dual group
  (LS §2.1, after Tits): the simple ones exist uniquely and satisfy the braid relations
  (`DualTits.SimpleLifts`), and two of them that act alike on the torus are equal
  (`IsDualTitsRigid`);
* `Weil.DeltaIIITwoChoiceCoherenceFromTitsStatement`: the change-of-choice result
  `ChiChoiceChangeStatement` of LS §2.5 and `Weil.DeltaIIITwoChoiceTitsStatement` give
  `Weil.DeltaIIITwoChoiceCoherenceStatement` (module
  `Langlands.Endoscopy.TransferFactor.WeilRelativeSteps`).

The file states and proves nothing else.
-/

noncomputable section

set_option backward.isDefEq.respectTransparency false

open CategoryTheory AlgebraicGeometry Langlands.GroupScheme
open Langlands.Endoscopy.LocalDuality Langlands.Endoscopy.Data Langlands.Endoscopy.Parameter

namespace Langlands.Endoscopy.TransferFactor.Weil

universe u

/-- Langlands–Shelstad §2.1 and §2.6, quasi-split `G`, data of `Weil.IsQuasiSplitTransferData`, at
admissible choices `c` for `(γ_H, γ_G)`: for the Γ-splitting `(c.base, c.dualTorus, c.rootHom)`
of `ᴸG = L.group` with the root pairing `c.rootDatum`, and for the Γ-splitting
`(c.baseH, c.dualTorus, c.rootHomH)` of `𝓗 = D.group` with the root pairing `c.rootDatumH`, the
root pairing is reduced, the simple dual Tits representatives exist uniquely and satisfy the braid
relations (`DualTits.SimpleLifts`), and the dual Tits representatives are rigid
(`IsDualTitsRigid`). -/
def DeltaIIITwoChoiceTitsStatement : Prop :=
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
      (c.rootDatum.IsReduced ∧ DualTits.SimpleLifts L.group c.base c.dualTorus c.rootHom ∧
          IsDualTitsRigid L.group c.rootDatum c.base c.dualTorus c.rootHom) ∧
        c.rootDatumH.IsReduced ∧ DualTits.SimpleLifts D.group c.baseH c.dualTorus c.rootHomH ∧
          IsDualTitsRigid D.group c.rootDatumH c.baseH c.dualTorus c.rootHomH

/-- Langlands–Shelstad §§2.5–2.6, quasi-split `G`, data of `Weil.IsQuasiSplitTransferData`: the
change of the cochain `r_p` under a change of choices (`ChiChoiceChangeStatement`) and the Tits
facts of `DeltaIIITwoChoiceTitsStatement` give the coherence of the χ-data embeddings on both
sides at admissible choices (`Weil.DeltaIIITwoChoiceCoherenceStatement`). -/
def DeltaIIITwoChoiceCoherenceFromTitsStatement : Prop :=
  ChiChoiceChangeStatement.{u, u, u, u, u} → DeltaIIITwoChoiceTitsStatement.{u} →
    Weil.DeltaIIITwoChoiceCoherenceStatement.{u}

end Langlands.Endoscopy.TransferFactor.Weil
