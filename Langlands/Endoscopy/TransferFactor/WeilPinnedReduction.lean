import Langlands.Endoscopy.TransferFactor.WeilCoherencePinned
import Langlands.Endoscopy.Cover.PinnedDualGroupRepin

/-! # Pinned realizations of the splittings of admissible choices from root-datum comparisons, with
a Weil-type group

For the data of `Weil.IsQuasiSplitTransferData` and admissible choices `c` for `(γ_H, γ_G)`, this
file states:

* `Weil.DeltaIIITwoChoiceRootDatumStatement`: the flipped root pairings `c.rootDatum.flip` and
  `c.rootDatumH.flip` are identified with the flipped root data of the pinnings `dG` and `dH` by
  equivalences of root pairings `e_G`, `e_H` such that `c.dualTorus t = jH(t ∘ e_G ∘ ℓ)` and
  `c.dualTorus t = jH(t ∘ e_H)`;
* `Weil.DeltaIIITwoChoicePinnedFromRepinStatement`: `Cover.PinnedDualGroup.RepinStatement`
  (module `Langlands.Endoscopy.Cover.PinnedDualGroupRepin`) and
  `Weil.DeltaIIITwoChoiceRootDatumStatement` give `Weil.DeltaIIITwoChoicePinnedStatement` (module
  `Langlands.Endoscopy.TransferFactor.WeilCoherencePinned`).

The file states and proves nothing else.
-/

noncomputable section

set_option backward.isDefEq.respectTransparency false

open CategoryTheory AlgebraicGeometry Langlands.GroupScheme
open Langlands.Endoscopy.LocalDuality Langlands.Endoscopy.Data Langlands.Endoscopy.Parameter

namespace Langlands.Endoscopy.TransferFactor.Weil

universe u

/-- Langlands–Shelstad §1.3, quasi-split `G`, data of `Weil.IsQuasiSplitTransferData`, at
admissible choices `c` for `(γ_H, γ_G)`: the admissible embedding identifies the root data. There
are an equivalence `e_G` of the flipped root datum of the pinning `dG` with `c.rootDatum.flip` such
that `c.dualTorus t = jH (t ∘ e_G ∘ ℓ)`, and an equivalence `e_H` of the flipped root datum of the
pinning `dH` with `c.rootDatumH.flip` such that `c.dualTorus t = jH (t ∘ e_H)`, for
`t ∈ T̂ = Hom(X_*(T_K), ℂ^×)`. -/
def DeltaIIITwoChoiceRootDatumStatement : Prop :=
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
      (∃ eG : RootPairing.Equiv dG.toSplitPinning.rootDatum.flip c.rootDatum.flip,
        ∀ t, c.dualTorus t = jH (t.comp (eG.weightMap.toAddMonoidHom.comp ℓ).toMultiplicative)) ∧
      ∃ eH : RootPairing.Equiv dH.toSplitPinning.rootDatum.flip c.rootDatumH.flip,
        ∀ t, c.dualTorus t = jH (t.comp eH.weightMap.toAddMonoidHom.toMultiplicative)

/-- Langlands–Shelstad §§1.3, 2.6, quasi-split `G`, data of `Weil.IsQuasiSplitTransferData`: the
repinning of pinned dual groups along a splitting of their torus
(`Cover.PinnedDualGroup.RepinStatement`) and the identification of the root data of admissible
choices with those of the pinnings (`DeltaIIITwoChoiceRootDatumStatement`) give the realization of
the splittings of admissible choices by pinned dual groups (`DeltaIIITwoChoicePinnedStatement`). -/
def DeltaIIITwoChoicePinnedFromRepinStatement : Prop :=
  Cover.PinnedDualGroup.RepinStatement.{u, u, u} → DeltaIIITwoChoiceRootDatumStatement.{u} →
    DeltaIIITwoChoicePinnedStatement.{u}

end Langlands.Endoscopy.TransferFactor.Weil
