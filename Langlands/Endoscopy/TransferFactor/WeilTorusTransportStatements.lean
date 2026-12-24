import Langlands.Endoscopy.TransferFactor.WeilRelativeSteps

/-! # Langlands–Shelstad Theorem 3.7.A, transport of tori, Weil-type group: statements

Langlands–Shelstad, *On the definition of transfer factors*, §1.2–1.3 and the proof of Theorem
3.7.A. This module states two propositions, in the namespace
`Langlands.Endoscopy.TransferFactor.Weil`, for the data of `Weil.IsQuasiSplitTransferData` (module
`Langlands.Endoscopy.TransferFactor.WeilRelativeStatements`):

* `EndoscopicRootCorrespondenceStatement`: the map `ℓ : X_*(T_H) → X_*(T)` of the data carries
  every coroot of the pinning of `H` to a coroot of the pinning of `G`, and the corresponding root
  of `G` composed with `ℓ` is the root of `H` (LS §1.2–1.3: the roots of `Ĥ` are roots of `Ĝ`,
  with the same coroots);
* `DeltaZeroTorusTransportReductionStatement`: this proposition implies the step
  `Weil.DeltaZeroTorusTransportStatement` of the module
  `Langlands.Endoscopy.TransferFactor.WeilRelativeSteps`.

The module states these propositions and does not prove them.
-/

noncomputable section

set_option backward.isDefEq.respectTransparency false

open CategoryTheory AlgebraicGeometry Langlands.GroupScheme
open Langlands.Endoscopy.LocalDuality Langlands.Endoscopy.Data Langlands.Endoscopy.Parameter
open scoped CategoryTheory.MonObj

namespace Langlands.Endoscopy.TransferFactor.Weil

universe u

/-- For data satisfying `Weil.IsQuasiSplitTransferData`: for every root index `j` of the pinning
of `H` there is a root index `i` of the pinning of `G` such that `ℓ` carries the coroot `β_j^∨` of
`H` to the coroot `α_i^∨` of `G`, and `⟨α_i, ℓ y⟩ = ⟨β_j, y⟩` for every cocharacter `y` of the
pinned torus of `H`. Dually: `Ĥ ⊆ Ĝ` share the maximal torus `T̂_H = T̂`, every root of `Ĥ` with
respect to it is a root of `Ĝ`, and its coroot in `Ĥ` is its coroot in `Ĝ` (LS §1.2–1.3). -/
def EndoscopicRootCorrespondenceStatement : Prop :=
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
    ∀ j : dH.toSplitPinning.rootIndex, ∃ i : dG.toSplitPinning.rootIndex,
      ℓ (dH.toSplitPinning.rootDatum.coroot j) = dG.toSplitPinning.rootDatum.coroot i ∧
      ∀ y : cocharacterLattice dH.toSplitPinning.torus,
        dG.toSplitPinning.rootDatum.toLinearMap (dG.toSplitPinning.rootDatum.root i) (ℓ y) =
          dH.toSplitPinning.rootDatum.toLinearMap (dH.toSplitPinning.rootDatum.root j) y

/-- `EndoscopicRootCorrespondenceStatement` implies the transport of tori
`Weil.DeltaZeroTorusTransportStatement` (LS, proof of Theorem 3.7.A). -/
def DeltaZeroTorusTransportReductionStatement : Prop :=
  EndoscopicRootCorrespondenceStatement.{u} → DeltaZeroTorusTransportStatement.{u}

end Langlands.Endoscopy.TransferFactor.Weil
