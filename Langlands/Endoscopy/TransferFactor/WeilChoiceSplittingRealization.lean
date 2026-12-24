import Langlands.Endoscopy.TransferFactor.WeilRelativeStatements

/-! # Pinned dual groups for the Γ-splittings of admissible choices, with a Weil-type group

For the data of `Weil.IsQuasiSplitTransferData` and admissible choices `c` for `(γ_H, γ_G)`, the
Γ-splittings `(c.base, c.dualTorus, c.rootHom, s₀)` of `ᴸG = L.group` and
`(c.baseH, c.dualTorus, c.rootHomH, sH)` of `𝓗 = D.group` are splittings of the dual groups
`Ĝ` and `Ĥ` in the sense of Langlands–Shelstad, *On the definition of transfer factors*, §2.6.
This file states that they are the pinnings of pinned complex dual groups
(`Cover.PinnedDualGroup`) of the root pairings `c.rootDatum` and `c.rootDatumH` with these bases,
realized in the same matrix L-groups, for which `s₀` and `sH` are pinned Weil sections
(`Cover.IsPinnedWeilSection`):

* `Weil.ChoiceSplittingRealizationStatement`.

The file states and proves nothing else.
-/

noncomputable section

set_option backward.isDefEq.respectTransparency false

open CategoryTheory AlgebraicGeometry Langlands.GroupScheme
open Langlands.Endoscopy.LocalDuality Langlands.Endoscopy.Data Langlands.Endoscopy.Parameter

namespace Langlands.Endoscopy.TransferFactor.Weil

universe u

/-- Langlands–Shelstad §2.6, quasi-split `G`, data of `Weil.IsQuasiSplitTransferData`, at admissible
choices `c` for `(γ_H, γ_G)`: the Γ-splitting `(c.base, c.dualTorus, c.rootHom)` of `ᴸG = L.group`
is the pinning of a pinned complex dual group of `(c.rootDatum, c.base)` realized in `L`, for which
`s₀` is a pinned Weil section: its torus embedding is `c.dualTorus` and its simple root
homomorphisms are those of `c.rootHom`. Likewise the Γ-splitting `(c.baseH, c.dualTorus,
c.rootHomH)` of `𝓗 = D.group` is the pinning of a pinned complex dual group of
`(c.rootDatumH, c.baseH)` realized in `𝓗`, for which `sH` is a pinned Weil section. -/
def ChoiceSplittingRealizationStatement : Prop :=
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
    (jH : PinnedDualTorus dH →* ComplexGL L.n) (s₀ sH : W → ComplexGL L.n)
    (hD : Weil.IsQuasiSplitTransferData D q a₀ dsc dG dH ℓ pair art jH s₀ sH)
    (γH : affinePoints H (CommAlgCat.of F F)) (γG : affinePoints G (CommAlgCat.of F F))
    (c : QuasiSplitChoice F K L G H),
    IsQuasiSplitChoice D q a₀ dsc dG dH ℓ pair art jH s₀ sH γH γG c →
    (∃ Dc : Cover.PinnedDualGroup c.rootDatum c.base L.toMatrixLGroup,
      Cover.IsPinnedWeilSection c.rootDatum c.base L.toMatrixLGroup
          { q with continuous_toFun := hD.continuous } Dc s₀ ∧
        (∀ t, Dc.torusEmbedding t = c.dualTorus t) ∧
        ∀ a ∈ c.base.support, Dc.rootEmbedding a = c.rootHom a) ∧
    ∀ hH : IsConnected ((fun g => (g, (1 : W))) ⁻¹' (D.group : Set (ComplexGL L.n × W))),
      ∃ DcH : Cover.PinnedDualGroup c.rootDatumH c.baseH ⟨L.n, D.group, hH⟩,
        Cover.IsPinnedWeilSection c.rootDatumH c.baseH ⟨L.n, D.group, hH⟩
            { q with continuous_toFun := hD.continuous } DcH sH ∧
          (∀ t, DcH.torusEmbedding t = c.dualTorus t) ∧
          ∀ a ∈ c.baseH.support, DcH.rootEmbedding a = c.rootHomH a

end Langlands.Endoscopy.TransferFactor.Weil
