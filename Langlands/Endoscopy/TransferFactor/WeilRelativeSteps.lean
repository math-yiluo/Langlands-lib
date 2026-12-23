import Langlands.Endoscopy.TransferFactor.WeilRelativeStatements
import Langlands.Endoscopy.TransferFactor.ChoiceCentralizer
import Langlands.Endoscopy.TransferFactor.DeltaIUniqueness
import Langlands.Endoscopy.TransferFactor.DeltaIIITwoUniqueness
import Langlands.Endoscopy.TransferFactor.DeltaIIITwoCocycleClass
import Langlands.Endoscopy.TransferFactor.ChiEmbeddingCoherence
import Langlands.Endoscopy.TransferFactor.TransportSteps
import Langlands.Endoscopy.TransferFactor.RelativeSteps
import Langlands.Endoscopy.TransferFactor.SplittingChange
import Langlands.Endoscopy.TransferFactor.ADataChange
import Langlands.Endoscopy.TransferFactor.ADataChangeValue
import Langlands.Endoscopy.TransferFactor.TransportReductionStatement

/-! # The steps of Langlands–Shelstad Theorem 3.7.A, with a Weil-type group (statements)

The statements of the steps of Langlands–Shelstad, *On the definition of transfer factors*,
Theorem 3.7.A and its proof, and of the implications between them, for the data of
`Weil.IsQuasiSplitTransferData` (module
`Langlands.Endoscopy.TransferFactor.WeilRelativeStatements`).
Each statement has the name, in the namespace `Langlands.Endoscopy.TransferFactor.Weil`, of the
statement of the same content in the namespace `Langlands.Endoscopy.TransferFactor`, and differs
from it only in the hypothesis on the fixed data (`Weil.IsQuasiSplitTransferData` instead of
`IsQuasiSplitTransferData`) and in referring to the statements of this module. The last statement,
`DeltaZeroIndependenceReductionStatement`, has the conclusion `Weil.DeltaZeroIndependenceStatement`.

The module states the steps and the implications and proves nothing.
-/

noncomputable section

set_option backward.isDefEq.respectTransparency false

open CategoryTheory AlgebraicGeometry Langlands.GroupScheme
open Langlands.Endoscopy.LocalDuality Langlands.Endoscopy.Data Langlands.Endoscopy.Parameter
open scoped CategoryTheory.MonObj

namespace Langlands.Endoscopy.TransferFactor.Weil

universe u

/-- For strongly regular `γ_G` and admissible choices `c` for `(γ_H, γ_G)` (Langlands–Shelstad
§3, quasi-split `G`), the centralizer of `γ_T = c.image` in `G(K)` lies in `T(K)` for the maximal
torus `T` of `c`. -/
def ChoiceCentralizerLeTorusStatement : Prop :=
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
      CentralizerLeTorus F K (choiceWithTorus a₀ c.inclusion c.isMaximal) c.image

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
    Weil.IsQuasiSplitTransferData D q a₀ dsc dG dH ℓ pair art jH s₀ sH →
    ∀ (γH : affinePoints H (CommAlgCat.of F F)) (γG : affinePoints G (CommAlgCat.of F F))
      (c : QuasiSplitChoice F K L G H),
      IsStronglyRegularPoint F K γG →
      IsQuasiSplitChoice D q a₀ dsc dG dH ℓ pair art jH s₀ sH γH γG c →
      ∀ v : ℂˣ,
      IsDeltaIValue F K (choiceWithTorus a₀ c.inclusion c.isMaximal) dsc c.aData c.sT v →
        deltaI F K (choiceWithTorus a₀ c.inclusion c.isMaximal) dsc c.aData c.sT = v

/-- Langlands–Shelstad §3.5 with (2.6.1), (2.6.2), quasi-split `G`: for admissible choices `c`
for `(γ_H, γ_G)`, every value `v` of `Δ_III₂(γ_H, γ_G)` for the data of `c` is the factor
`deltaIIITwo` used in `deltaZero`. -/
def DeltaIIITwoChoiceValueEqStatement : Prop :=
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
      ∀ v : ℂˣ,
      IsDeltaIIITwoValue D c.rootDatum c.base c.rootDatumH c.baseH
          (characterLattice.galoisRepresentation F K c.torus)
          (cocharacterLattice.galoisRepresentation F K c.torus) q (pair c.torus)
          (Abelianization.of c.image) c.weilChi c.dualTorus c.rootHom c.rootHomH s₀ sH v →
        deltaIIITwo D c.rootDatum c.base c.rootDatumH c.baseH
          (characterLattice.galoisRepresentation F K c.torus)
          (cocharacterLattice.galoisRepresentation F K c.torus) q (pair c.torus)
          (Abelianization.of c.image) c.weilChi c.dualTorus c.rootHom c.rootHomH s₀ sH = v

/-- Langlands–Shelstad §2.5–§2.6 and §3.5, quasi-split `G`: for admissible choices `c` for
`(γ_H, γ_G)`, every function `a` satisfying `IsDeltaIIITwoCocycle` for the data of `c` is a
1-cocycle of `W` in `T̂`, and any two such functions `a₁`, `a₂` differ by a coboundary:
`a₂(w) = a₁(w) · (w t) t⁻¹` for some `t ∈ T̂`. -/
def DeltaIIITwoChoiceCocycleClassStatement : Prop :=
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
      (∀ a, IsDeltaIIITwoCocycle D c.rootDatum c.base c.rootDatumH c.baseH
          (characterLattice.galoisRepresentation F K c.torus)
          (cocharacterLattice.galoisRepresentation F K c.torus) q c.weilChi c.dualTorus
          c.rootHom c.rootHomH s₀ sH a →
        IsDualCocycle q (cocharacterLattice.galoisRepresentation F K c.torus) a) ∧
      ∀ a₁ a₂, IsDeltaIIITwoCocycle D c.rootDatum c.base c.rootDatumH c.baseH
          (characterLattice.galoisRepresentation F K c.torus)
          (cocharacterLattice.galoisRepresentation F K c.torus) q c.weilChi c.dualTorus
          c.rootHom c.rootHomH s₀ sH a₁ →
        IsDeltaIIITwoCocycle D c.rootDatum c.base c.rootDatumH c.baseH
          (characterLattice.galoisRepresentation F K c.torus)
          (cocharacterLattice.galoisRepresentation F K c.torus) q c.weilChi c.dualTorus
          c.rootHom c.rootHomH s₀ sH a₂ →
        ∃ t, ∀ w, a₂ w = a₁ w *
          (dualAct q (cocharacterLattice.galoisRepresentation F K c.torus) w t * t⁻¹)

/-- Langlands–Shelstad §2.6, quasi-split `G`, at admissible choices `c` for `(γ_H, γ_G)`: the
χ-data embeddings `ξ_T : ᴸT → ᴸG` and `ξ_{T_H} : ᴸT_H → ᴸH` built from the χ-data of `c`, the
Γ-splittings `(c.base, c.rootHom, s₀)` of `L.group` and `(c.baseH, c.rootHomH, sH)` of
`D.group`, and the dual torus `c.dualTorus` are coherent (`IsChiEmbeddingCoherent`). -/
def DeltaIIITwoChoiceCoherenceStatement : Prop :=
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
      IsChiEmbeddingCoherent L.group c.rootDatum c.base
          (characterLattice.galoisRepresentation F K c.torus)
          (cocharacterLattice.galoisRepresentation F K c.torus) q c.weilChi c.dualTorus
          c.rootHom s₀ ∧
        IsChiEmbeddingCoherent D.group c.rootDatumH c.baseH
          (characterLattice.galoisRepresentation F K c.torus)
          (cocharacterLattice.galoisRepresentation F K c.torus) q c.weilChi c.dualTorus
          c.rootHomH sH

/-- For quasi-split `G`, data satisfying `Weil.IsQuasiSplitTransferData`, a strongly regular
`γ_G ∈ G(F)` and an admissible choice `c` for `(γ_H, γ_G)`, the centralizer of `γ_H` in `H(K)`
lies in `T_H(K)`: `γ_H` is strongly regular in `H` (it is strongly `G`-regular, LS §1.3). -/
def EndoscopicCentralizerLeTorusStatement : Prop :=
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
      CentralizerLeImage F K c.inclusionH γH

/-- For quasi-split `G`, data satisfying `Weil.IsQuasiSplitTransferData`, a strongly regular `γ_G`
and admissible choices `c`, `c'` for `(γ_H, γ_G)` whose tori `T`, `T'` contain the centralizers
of `γ_T`, `γ_{T'}` in `G(K)` and whose tori `T_H`, `T'_H` contain the centralizer of `γ_H` in
`H(K)`: for all `h, h' ∈ G_sc(K)` with `h γ_G h⁻¹ = γ_T` and `h' γ_G h'⁻¹ = γ_{T'}` there are
isomorphisms `T ≅ T'`, `T_sc ≅ T'_sc` and `T_H ≅ T'_H` over `F` satisfying `IsChoiceTransport`
(LS, proof of Theorem 3.7.A: the two admissible embeddings differ by `Int(x)`, `x ∈ G_sc(K)`,
restricting to an `F`-isomorphism `T → T'`). -/
def DeltaZeroTorusTransportStatement : Prop :=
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
      (c c' : QuasiSplitChoice F K L G H),
      IsStronglyRegularPoint F K γG →
      IsQuasiSplitChoice D q a₀ dsc dG dH ℓ pair art jH s₀ sH γH γG c →
      IsQuasiSplitChoice D q a₀ dsc dG dH ℓ pair art jH s₀ sH γH γG c' →
      CentralizerLeTorus F K (choiceWithTorus a₀ c.inclusion c.isMaximal) c.image →
      CentralizerLeTorus F K (choiceWithTorus a₀ c'.inclusion c'.isMaximal) c'.image →
      CentralizerLeImage F K c.inclusionH γH → CentralizerLeImage F K c'.inclusionH γH →
      ∀ h h' : affinePoints a₀.cover (CommAlgCat.of F K),
        coverPoints F K a₀ h * GaloisPoint.extend F K G γG * (coverPoints F K a₀ h)⁻¹ =
          torusPoints F K (choiceWithTorus a₀ c.inclusion c.isMaximal)
            (GaloisPoint.extend F K c.torus.toGrp c.image) →
        coverPoints F K a₀ h' * GaloisPoint.extend F K G γG * (coverPoints F K a₀ h')⁻¹ =
          torusPoints F K (choiceWithTorus a₀ c'.inclusion c'.isMaximal)
            (GaloisPoint.extend F K c'.torus.toGrp c'.image) →
        ∃ (φ : c.torus ≅ c'.torus)
          (φsc : (choiceWithTorus a₀ c.inclusion c.isMaximal).scTorus ≅
            (choiceWithTorus a₀ c'.inclusion c'.isMaximal).scTorus)
          (ψ : c.torusH ≅ c'.torusH),
          IsChoiceTransport a₀ γG c c' h h' φ φsc ψ

/-- For quasi-split `G`, data satisfying `Weil.IsQuasiSplitTransferData`, a strongly regular
`γ_G` and admissible choices `c`, `c'` for `(γ_H, γ_G)` satisfying the centralizer conditions of
`DeltaZeroTorusTransportStatement`, and isomorphisms `φ`, `φ_sc`, `ψ` satisfying
`IsChoiceTransport`: there are `a`-data, χ-data, `s_T`, root data with bases, an embedding
`T̂ → Ĝ` and root homomorphisms for the embedding data of `c'` such that `c'` with these fields
is admissible, `Δ_II` and `Δ_IV` are those of `c` (LS Lemma 3.3.B, §3.6), every product
`Δ_I Δ_III₁` of values for `c` is such a product for the new choices (LS Lemmas 3.2.B and 3.4.A),
and every value of `Δ_III₂` for `c` is a value for the new choices (the remark before LS
Lemma 3.5.A). -/
def DeltaZeroAlongTransportStatement : Prop :=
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
    (v : AbsoluteValue F ℝ),
    Weil.IsQuasiSplitTransferData D q a₀ dsc dG dH ℓ pair art jH s₀ sH →
    ∀ (γH : affinePoints H (CommAlgCat.of F F)) (γG : affinePoints G (CommAlgCat.of F F))
      (c c' : QuasiSplitChoice F K L G H),
      IsStronglyRegularPoint F K γG →
      IsQuasiSplitChoice D q a₀ dsc dG dH ℓ pair art jH s₀ sH γH γG c →
      IsQuasiSplitChoice D q a₀ dsc dG dH ℓ pair art jH s₀ sH γH γG c' →
      CentralizerLeTorus F K (choiceWithTorus a₀ c.inclusion c.isMaximal) c.image →
      CentralizerLeTorus F K (choiceWithTorus a₀ c'.inclusion c'.isMaximal) c'.image →
      CentralizerLeImage F K c.inclusionH γH → CentralizerLeImage F K c'.inclusionH γH →
      ∀ (h h' : affinePoints a₀.cover (CommAlgCat.of F K)) (φ : c.torus ≅ c'.torus)
        (φsc : (choiceWithTorus a₀ c.inclusion c.isMaximal).scTorus ≅
          (choiceWithTorus a₀ c'.inclusion c'.isMaximal).scTorus)
        (ψ : c.torusH ≅ c'.torusH),
        IsChoiceTransport a₀ γG c c' h h' φ φsc ψ →
      ∃ (aData : splitCharacters F K c'.torus → Kˣ)
        (chi : splitCharacters F K c'.torus → Kˣ → ℂˣ)
        (weilChi : splitCharacters F K c'.torus → W → ℂˣ)
        (sT : Multiplicative (cocharacterLattice
          ((CommGroupScheme.baseChange (algebraBaseMap F K)).obj c'.torus)) →* ℂˣ)
        (rootDatum : RootPairing (rootFinset K c'.inclusion) ℤ (splitCharacters F K c'.torus)
          (cocharacterLattice ((CommGroupScheme.baseChange (algebraBaseMap F K)).obj c'.torus)))
        (base : rootDatum.Base)
        (rootDatumH : RootPairing (rootFinsetFrom K c'.inclusion c'.inclusionH c'.embedding) ℤ
          (splitCharacters F K c'.torus)
          (cocharacterLattice ((CommGroupScheme.baseChange (algebraBaseMap F K)).obj c'.torus)))
        (baseH : rootDatumH.Base)
        (dualTorus : (Multiplicative (cocharacterLattice
          ((CommGroupScheme.baseChange (algebraBaseMap F K)).obj c'.torus)) →* ℂˣ) →*
            ComplexGL L.n)
        (rootHom : rootFinset K c'.inclusion → Multiplicative ℂ →* ComplexGL L.n)
        (rootHomH : rootFinsetFrom K c'.inclusion c'.inclusionH c'.embedding →
          Multiplicative ℂ →* ComplexGL L.n),
        IsQuasiSplitChoice D q a₀ dsc dG dH ℓ pair art jH s₀ sH γH γG
            { c' with
              aData := aData, chi := chi, weilChi := weilChi, sT := sT,
              rootDatum := rootDatum, base := base, rootDatumH := rootDatumH, baseH := baseH,
              dualTorus := dualTorus, rootHom := rootHom, rootHomH := rootHomH } ∧
          deltaIIOf K c'.inclusion c'.inclusionH c'.embedding aData chi c'.point =
            deltaIIOf K c.inclusion c.inclusionH c.embedding c.aData c.chi c.point ∧
          deltaIVOf K v c'.inclusion c'.inclusionH c'.embedding c'.point =
            deltaIVOf K v c.inclusion c.inclusionH c.embedding c.point ∧
          (∀ v₁ v₃ : ℂˣ,
            IsDeltaIValue F K (choiceWithTorus a₀ c.inclusion c.isMaximal) dsc c.aData c.sT v₁ →
            IsDeltaIIIOneValue F K (choiceWithTorus a₀ c.inclusion c.isMaximal) γG c.image c.sT
              v₃ →
            ∃ v₁' v₃' : ℂˣ,
              IsDeltaIValue F K (choiceWithTorus a₀ c'.inclusion c'.isMaximal) dsc aData sT v₁' ∧
              IsDeltaIIIOneValue F K (choiceWithTorus a₀ c'.inclusion c'.isMaximal) γG c'.image
                sT v₃' ∧
              v₁' * v₃' = v₁ * v₃) ∧
          ∀ w : ℂˣ,
            IsDeltaIIITwoValue D c.rootDatum c.base c.rootDatumH c.baseH
              (characterLattice.galoisRepresentation F K c.torus)
              (cocharacterLattice.galoisRepresentation F K c.torus) q (pair c.torus)
              (Abelianization.of c.image) c.weilChi c.dualTorus c.rootHom c.rootHomH s₀ sH w →
            IsDeltaIIITwoValue D rootDatum base rootDatumH baseH
              (characterLattice.galoisRepresentation F K c'.torus)
              (cocharacterLattice.galoisRepresentation F K c'.torus) q (pair c'.torus)
              (Abelianization.of c'.image) weilChi dualTorus rootHom rootHomH s₀ sH w

/-- The transport step of Langlands–Shelstad's proof of Theorem 3.7.A (Lemmas 3.2.B, 3.3.B,
3.4.A, the remark in §3.5 and §3.6), for quasi-split `G` and strongly regular `γ_G`: given two
admissible choices `c` and `c'` for `(γ_H, γ_G)`, the embedding data of `c'` (the tori, the
admissible embedding `T_H → T` and the point `δ_H`) carry admissible remaining choices (`a`-data,
χ-data, `s_T`, root data with bases, the embedding `T̂ → Ĝ` and the root homomorphisms of the
Γ-splittings) for which `Δ_0` equals `Δ_0` for `c`. -/
def DeltaZeroTransportStatement : Prop :=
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
    (v : AbsoluteValue F ℝ),
    Weil.IsQuasiSplitTransferData D q a₀ dsc dG dH ℓ pair art jH s₀ sH →
    ∀ (γH : affinePoints H (CommAlgCat.of F F)) (γG : affinePoints G (CommAlgCat.of F F))
      (c c' : QuasiSplitChoice F K L G H),
      IsStronglyRegularPoint F K γG →
      IsQuasiSplitChoice D q a₀ dsc dG dH ℓ pair art jH s₀ sH γH γG c →
      IsQuasiSplitChoice D q a₀ dsc dG dH ℓ pair art jH s₀ sH γH γG c' →
      ∃ (aData : splitCharacters F K c'.torus → Kˣ)
        (chi : splitCharacters F K c'.torus → Kˣ → ℂˣ)
        (weilChi : splitCharacters F K c'.torus → W → ℂˣ)
        (sT : Multiplicative (cocharacterLattice
          ((CommGroupScheme.baseChange (algebraBaseMap F K)).obj c'.torus)) →* ℂˣ)
        (rootDatum : RootPairing (rootFinset K c'.inclusion) ℤ (splitCharacters F K c'.torus)
          (cocharacterLattice ((CommGroupScheme.baseChange (algebraBaseMap F K)).obj c'.torus)))
        (base : rootDatum.Base)
        (rootDatumH : RootPairing (rootFinsetFrom K c'.inclusion c'.inclusionH c'.embedding) ℤ
          (splitCharacters F K c'.torus)
          (cocharacterLattice ((CommGroupScheme.baseChange (algebraBaseMap F K)).obj c'.torus)))
        (baseH : rootDatumH.Base)
        (dualTorus : (Multiplicative (cocharacterLattice
          ((CommGroupScheme.baseChange (algebraBaseMap F K)).obj c'.torus)) →* ℂˣ) →*
            ComplexGL L.n)
        (rootHom : rootFinset K c'.inclusion → Multiplicative ℂ →* ComplexGL L.n)
        (rootHomH : rootFinsetFrom K c'.inclusion c'.inclusionH c'.embedding →
          Multiplicative ℂ →* ComplexGL L.n),
        IsQuasiSplitChoice D q a₀ dsc dG dH ℓ pair art jH s₀ sH γH γG
            { c' with
              aData := aData, chi := chi, weilChi := weilChi, sT := sT,
              rootDatum := rootDatum, base := base, rootDatumH := rootDatumH, baseH := baseH,
              dualTorus := dualTorus, rootHom := rootHom, rootHomH := rootHomH } ∧
          deltaZero D q a₀ dsc pair s₀ sH v γG
            { c' with
              aData := aData, chi := chi, weilChi := weilChi, sT := sT,
              rootDatum := rootDatum, base := base, rootDatumH := rootDatumH, baseH := baseH,
              dualTorus := dualTorus, rootHom := rootHom, rootHomH := rootHomH } =
            deltaZero D q a₀ dsc pair s₀ sH v γG c

/-- The change of `s_T`, of the Borel subgroups and of the Γ-splittings in Langlands–Shelstad's
proof of Theorem 3.7.A (§3.1: `s_T` depends only on the embedding; (2.6.1), (2.6.2) and the
remark in §3.5), for quasi-split `G` and strongly regular `γ_G`: if the choices `c` and the
choices obtained from `c` by replacing `s_T`, the root data with their bases, the embedding
`T̂ → Ĝ` and the root homomorphisms of the Γ-splittings are both admissible for `(γ_H, γ_G)`, then
they give the same `Δ_0`. -/
def DeltaZeroSplittingChangeStatement : Prop :=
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
    (v : AbsoluteValue F ℝ),
    Weil.IsQuasiSplitTransferData D q a₀ dsc dG dH ℓ pair art jH s₀ sH →
    ∀ (γH : affinePoints H (CommAlgCat.of F F)) (γG : affinePoints G (CommAlgCat.of F F))
      (c : QuasiSplitChoice F K L G H)
      (sT : Multiplicative (cocharacterLattice
        ((CommGroupScheme.baseChange (algebraBaseMap F K)).obj c.torus)) →* ℂˣ)
      (rootDatum : RootPairing (rootFinset K c.inclusion) ℤ (splitCharacters F K c.torus)
        (cocharacterLattice ((CommGroupScheme.baseChange (algebraBaseMap F K)).obj c.torus)))
      (base : rootDatum.Base)
      (rootDatumH : RootPairing (rootFinsetFrom K c.inclusion c.inclusionH c.embedding) ℤ
        (splitCharacters F K c.torus)
        (cocharacterLattice ((CommGroupScheme.baseChange (algebraBaseMap F K)).obj c.torus)))
      (baseH : rootDatumH.Base)
      (dualTorus : (Multiplicative (cocharacterLattice
        ((CommGroupScheme.baseChange (algebraBaseMap F K)).obj c.torus)) →* ℂˣ) →*
          ComplexGL L.n)
      (rootHom : rootFinset K c.inclusion → Multiplicative ℂ →* ComplexGL L.n)
      (rootHomH : rootFinsetFrom K c.inclusion c.inclusionH c.embedding →
        Multiplicative ℂ →* ComplexGL L.n),
      IsStronglyRegularPoint F K γG →
      IsQuasiSplitChoice D q a₀ dsc dG dH ℓ pair art jH s₀ sH γH γG c →
      IsQuasiSplitChoice D q a₀ dsc dG dH ℓ pair art jH s₀ sH γH γG
        { c with
          sT := sT, rootDatum := rootDatum, base := base, rootDatumH := rootDatumH,
          baseH := baseH, dualTorus := dualTorus, rootHom := rootHom, rootHomH := rootHomH } →
      deltaZero D q a₀ dsc pair s₀ sH v γG c =
        deltaZero D q a₀ dsc pair s₀ sH v γG
          { c with
            sT := sT, rootDatum := rootDatum, base := base, rootDatumH := rootDatumH,
            baseH := baseH, dualTorus := dualTorus, rootHom := rootHom, rootHomH := rootHomH }

/-- The change of `a`-data in Langlands–Shelstad's proof of Theorem 3.7.A (Lemmas 3.2.C and 3.3.C,
with the computation of Lemma 3.2.D), for quasi-split `G` and strongly regular `γ_G`: if the
choices `c` and the choices obtained from `c` by replacing the `a`-data are both admissible for
`(γ_H, γ_G)`, then they give the same `Δ_0`. -/
def DeltaZeroADataChangeStatement : Prop :=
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
    (v : AbsoluteValue F ℝ),
    Weil.IsQuasiSplitTransferData D q a₀ dsc dG dH ℓ pair art jH s₀ sH →
    ∀ (γH : affinePoints H (CommAlgCat.of F F)) (γG : affinePoints G (CommAlgCat.of F F))
      (c : QuasiSplitChoice F K L G H) (aData : splitCharacters F K c.torus → Kˣ),
      IsStronglyRegularPoint F K γG →
      IsQuasiSplitChoice D q a₀ dsc dG dH ℓ pair art jH s₀ sH γH γG c →
      IsQuasiSplitChoice D q a₀ dsc dG dH ℓ pair art jH s₀ sH γH γG { c with aData := aData } →
      deltaZero D q a₀ dsc pair s₀ sH v γG c =
        deltaZero D q a₀ dsc pair s₀ sH v γG { c with aData := aData }

/-- The change of χ-data in Langlands–Shelstad's proof of Theorem 3.7.A (Lemmas 3.3.D and 3.5.A),
for quasi-split `G` and strongly regular `γ_G`: if the choices `c` and the choices obtained from
`c` by replacing the χ-data (in both forms, as characters of `F_α^×` and of `W_{+α}`) are both
admissible for `(γ_H, γ_G)`, then they give the same `Δ_0`. -/
def DeltaZeroChiDataChangeStatement : Prop :=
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
    (v : AbsoluteValue F ℝ),
    Weil.IsQuasiSplitTransferData D q a₀ dsc dG dH ℓ pair art jH s₀ sH →
    ∀ (γH : affinePoints H (CommAlgCat.of F F)) (γG : affinePoints G (CommAlgCat.of F F))
      (c : QuasiSplitChoice F K L G H) (chi : splitCharacters F K c.torus → Kˣ → ℂˣ)
      (weilChi : splitCharacters F K c.torus → W → ℂˣ),
      IsStronglyRegularPoint F K γG →
      IsQuasiSplitChoice D q a₀ dsc dG dH ℓ pair art jH s₀ sH γH γG c →
      IsQuasiSplitChoice D q a₀ dsc dG dH ℓ pair art jH s₀ sH γH γG
        { c with chi := chi, weilChi := weilChi } →
      deltaZero D q a₀ dsc pair s₀ sH v γG c =
        deltaZero D q a₀ dsc pair s₀ sH v γG { c with chi := chi, weilChi := weilChi }

/-- The change of `Δ_I` under a change of `a`-data (Langlands–Shelstad, Lemma 3.2.C with the
computation of Lemma 3.2.D), for quasi-split `G`: if the choices `c` and the choices obtained from
`c` by replacing the `a`-data `c.aData` by `aData` are both admissible for `(γ_H, γ_G)`, then
`Δ_I` for `aData` is `Δ_I` for `c.aData` times `∏ χ_α(aData_α / c.aData_α)`, the product over
the symmetric Galois orbits of roots of `T` outside `H` (`aDataChangeFactor`), with the χ-data
`c.chi`. -/
def DeltaIADataChangeStatement : Prop :=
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
      (c : QuasiSplitChoice F K L G H) (aData : splitCharacters F K c.torus → Kˣ),
      IsStronglyRegularPoint F K γG →
      IsQuasiSplitChoice D q a₀ dsc dG dH ℓ pair art jH s₀ sH γH γG c →
      IsQuasiSplitChoice D q a₀ dsc dG dH ℓ pair art jH s₀ sH γH γG { c with aData := aData } →
      deltaI F K (choiceWithTorus a₀ c.inclusion c.isMaximal) dsc aData c.sT =
        deltaI F K (choiceWithTorus a₀ c.inclusion c.isMaximal) dsc c.aData c.sT *
          aDataChangeFactor (characterLattice.galoisRepresentation F K c.torus)
            (rootFinset K c.inclusion) (rootFinsetFrom K c.inclusion c.inclusionH c.embedding)
            c.chi c.aData aData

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
    Weil.IsQuasiSplitTransferData D q a₀ dsc dG dH ℓ pair art jH s₀ sH →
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

/-- The reduction of the transport step of Langlands–Shelstad Theorem 3.7.A: the centralizer
bridge `ChoiceCentralizerLeTorusStatement`, the uniqueness of `Δ_I` values
(`DeltaIChoiceValueEqStatement`) and of `Δ_III₂` values (`DeltaIIITwoChoiceValueEqStatement`), and
the three transport steps `EndoscopicCentralizerLeTorusStatement`,
`DeltaZeroTorusTransportStatement` and `DeltaZeroAlongTransportStatement` together imply
`DeltaZeroTransportStatement`: for quasi-split `G`, strongly regular `γ_G` and two admissible
choices `c`, `c'` for `(γ_H, γ_G)`, the embedding data of `c'` carry admissible remaining choices
for which `Δ_0` equals `Δ_0` for `c`. -/
def DeltaZeroTransportReductionStatement : Prop :=
  Weil.ChoiceCentralizerLeTorusStatement.{u} → Weil.DeltaIChoiceValueEqStatement.{u} →
    Weil.DeltaIIITwoChoiceValueEqStatement.{u} → Weil.EndoscopicCentralizerLeTorusStatement.{u} →
      Weil.DeltaZeroTorusTransportStatement.{u} → Weil.DeltaZeroAlongTransportStatement.{u} →
        Weil.DeltaZeroTransportStatement.{u}

/-- The uniqueness of the value of `Δ_III₂` at admissible choices
(`DeltaIIITwoChoiceValueEqStatement`) and the cocycle class statement for the cocycle `a` of
Langlands–Shelstad §3.5 (`DeltaIIITwoChoiceCocycleClassStatement`) imply the χ-data step
`DeltaZeroChiDataChangeStatement` of Langlands–Shelstad's proof of Theorem 3.7.A (Lemmas 3.3.D
and 3.5.A). -/
def DeltaZeroChiDataChangeReductionStatement : Prop :=
  Weil.DeltaIIITwoChoiceValueEqStatement.{u} → Weil.DeltaIIITwoChoiceCocycleClassStatement.{u} →
    Weil.DeltaZeroChiDataChangeStatement.{u}

/-- The change of `Δ_I` under a change of `a`-data (`DeltaIADataChangeStatement`) implies the
a-data step `DeltaZeroADataChangeStatement` of Langlands–Shelstad's proof of Theorem 3.7.A: the
change of `Δ_II` (Lemma 3.3.C) cancels it, and the other three factors do not involve the
`a`-data. -/
def DeltaZeroADataChangeReductionStatement : Prop :=
  Weil.DeltaIADataChangeStatement.{u} → Weil.DeltaZeroADataChangeStatement.{u}

/-- The change of the values of `Δ_I` (`DeltaIValueADataChangeStatement`) and the uniqueness of
the value of `Δ_I` (`DeltaIChoiceValueEqStatement`) give the change of `deltaI` under a change of
`a`-data (`DeltaIADataChangeStatement`, Langlands–Shelstad Lemma 3.2.C). -/
def DeltaIADataChangeFromValueStatement : Prop :=
  Weil.DeltaIChoiceValueEqStatement.{u} → Weil.DeltaIValueADataChangeStatement.{u} →
    Weil.DeltaIADataChangeStatement.{u}

/-- The four steps of Langlands–Shelstad's proof of Theorem 3.7.A (transport to another admissible
embedding, and for a fixed embedding the changes of `s_T` with the Borel subgroups and
Γ-splittings, of `a`-data and of χ-data) imply Theorem 3.7.A for quasi-split `G`
(`DeltaZeroIndependenceStatement`). -/
def DeltaZeroIndependenceReductionStatement : Prop :=
  Weil.DeltaZeroTransportStatement.{u} → Weil.DeltaZeroSplittingChangeStatement.{u} →
    Weil.DeltaZeroADataChangeStatement.{u} → Weil.DeltaZeroChiDataChangeStatement.{u} →
      Weil.DeltaZeroIndependenceStatement.{u}

end Langlands.Endoscopy.TransferFactor.Weil
