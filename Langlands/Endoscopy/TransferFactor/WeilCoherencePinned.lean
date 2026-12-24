import Langlands.Endoscopy.TransferFactor.WeilRelativeSteps
import Langlands.Endoscopy.TransferFactor.ChiEmbeddingConjugacy
import Langlands.Endoscopy.TransferFactor.DualTitsCocycle
import Langlands.Endoscopy.Cover.PinnedDualGroup

/-! # The coherence of the χ-data embeddings at admissible choices from pinned dual groups, with a
Weil-type group

For the data of `Weil.IsQuasiSplitTransferData` and admissible choices `c` for `(γ_H, γ_G)`, the
χ-data embeddings of Langlands–Shelstad §2.6 are built from the Γ-splittings
`(c.base, c.dualTorus, c.rootHom, s₀)` of `ᴸG = L.group` and
`(c.baseH, c.dualTorus, c.rootHomH, sH)` of `𝓗 = D.group`. This file states:

* `Weil.DeltaIIITwoChoicePinnedStatement`: on both sides the root pairing is reduced and the
  splitting carried by `c` is the splitting of a pinned complex dual group realized in the matrix
  L-group (`Cover.PinnedDualGroup`): its torus embedding is `c.dualTorus` and its simple root
  homomorphisms are those of `c`;
* `Weil.DeltaIIITwoChoiceCoherenceFromPinnedStatement`: the change-of-choice result
  `ChiChoiceChangeStatement` of LS §2.5, the three statements on dual Tits elements of pinned
  dual groups (`Cover.PinnedDualGroup.SimpleTitsExistsStatement`, `SimpleTitsUniqueStatement`,
  `BraidStatement`) and `Weil.DeltaIIITwoChoicePinnedStatement` give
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

/-- Langlands–Shelstad §2.6, quasi-split `G`, data of `Weil.IsQuasiSplitTransferData`, at
admissible choices `c` for `(γ_H, γ_G)`: the root pairing `c.rootDatum` is reduced, and the
Γ-splitting `(c.base, c.dualTorus, c.rootHom)` of `ᴸG = L.group` is the splitting of a pinned
complex dual group `Ĝ_c` of `(c.rootDatum, c.base)` realized in `L`: the torus embedding of `Ĝ_c`
is `c.dualTorus`, and its simple root homomorphisms agree with `c.rootHom` on the simple roots.
Likewise `c.rootDatumH` is reduced and `(c.baseH, c.dualTorus, c.rootHomH)` is the splitting of a
pinned complex dual group of `(c.rootDatumH, c.baseH)` realized in `𝓗 = D.group`. -/
def DeltaIIITwoChoicePinnedStatement : Prop :=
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
      (c.rootDatum.IsReduced ∧
        ∃ Ĝc : Cover.PinnedDualGroup c.rootDatum c.base L.toMatrixLGroup,
          Ĝc.torusEmbedding = c.dualTorus ∧
            ∀ i ∈ c.base.support, Ĝc.rootEmbedding i = c.rootHom i) ∧
      c.rootDatumH.IsReduced ∧
        ∃ (hH : IsConnected ((fun g => (g, (1 : W))) ⁻¹' (D.group : Set (ComplexGL L.n × W))))
          (Ĥc : Cover.PinnedDualGroup c.rootDatumH c.baseH ⟨L.n, D.group, hH⟩),
          Ĥc.torusEmbedding = c.dualTorus ∧
            ∀ i ∈ c.baseH.support, Ĥc.rootEmbedding i = c.rootHomH i

/-- Langlands–Shelstad §§2.1, 2.5–2.6, quasi-split `G`, data of `Weil.IsQuasiSplitTransferData`:
the change of the cochain `r_p` under a change of choices (`ChiChoiceChangeStatement`), the
existence, uniqueness and braid relations of the simple dual Tits elements of pinned dual groups,
and the realization of the splittings of admissible choices by pinned dual groups
(`DeltaIIITwoChoicePinnedStatement`) give the coherence of the χ-data embeddings on both sides at
admissible choices (`Weil.DeltaIIITwoChoiceCoherenceStatement`). -/
def DeltaIIITwoChoiceCoherenceFromPinnedStatement : Prop :=
  ChiChoiceChangeStatement.{u, u, u, u, u} →
    Cover.PinnedDualGroup.SimpleTitsExistsStatement.{u, u, u} →
    Cover.PinnedDualGroup.SimpleTitsUniqueStatement.{u, u, u} →
    Cover.PinnedDualGroup.BraidStatement.{u, u, u} →
    DeltaIIITwoChoicePinnedStatement.{u} → Weil.DeltaIIITwoChoiceCoherenceStatement.{u}

end Langlands.Endoscopy.TransferFactor.Weil
