import Langlands.Endoscopy.TransferFactor.ArchRelativeStatements
import Langlands.Endoscopy.TransferFactor.WeilRelativeIndependence

/-! # Intermediate comparisons for the archimedean quasi-split transfer factor -/

noncomputable section

section

set_option backward.isDefEq.respectTransparency false

open CategoryTheory AlgebraicGeometry Langlands.GroupScheme
open Langlands.Endoscopy.LocalDuality
open scoped CategoryTheory.MonObj

namespace Langlands.Endoscopy.TransferFactor.Arch

universe u

def DeltaIIIOneValueEqStatement : Prop :=
  ∀ (F K : Type u) [Field F] [Field K] [Algebra F K] [CharZero F] [Fact (Nonempty (F ≃+* ℝ) ∨ Nonempty (F ≃+* ℂ))] [IsSepClosure F K]
    (G : GroupScheme (Spec (CommRingCat.of F))) (a : AlgebraicFundamentalGroup.Choice F G)
    (γG : affinePoints G (CommAlgCat.of F F))
    (γT : affinePoints a.torus.toGrp (CommAlgCat.of F F))
    (sT : Multiplicative (a.lattice K) →* ℂˣ) (v : ℂˣ),
    CentralizerLeTorus F K a γT →
      IsDeltaIIIOneValue F K a γG γT sT v → deltaIIIOne F K a γG γT sT = v

end Langlands.Endoscopy.TransferFactor.Arch

end

section

set_option backward.isDefEq.respectTransparency false

open CategoryTheory AlgebraicGeometry Langlands.GroupScheme
open Langlands.Endoscopy.LocalDuality Langlands.Endoscopy.Data Langlands.Endoscopy.Parameter
open scoped CategoryTheory.MonObj

namespace Langlands.Endoscopy.TransferFactor.Arch.Weil

universe u

/-- For strongly regular `γ_G` and admissible choices `c` for `(γ_H, γ_G)` (Langlands–Shelstad
§3, quasi-split `G`), the centralizer of `γ_T = c.image` in `G(K)` lies in `T(K)` for the maximal
torus `T` of `c`. -/
def ChoiceCentralizerLeTorusStatement : Prop :=
  ∀ (F K : Type u) [Field F] [Field K] [Algebra F K] [CharZero F] [Fact (Nonempty (F ≃+* ℝ) ∨ Nonempty (F ≃+* ℂ))] [IsSepClosure F K]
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
    TransferFactor.Weil.IsQuasiSplitTransferData D q a₀ dsc dG dH ℓ pair art jH s₀ sH →
    ∀ (γH : affinePoints H (CommAlgCat.of F F)) (γG : affinePoints G (CommAlgCat.of F F))
      (c : QuasiSplitChoice F K L G H),
      IsStronglyRegularPoint F K γG →
      IsQuasiSplitChoice D q a₀ dsc dG dH ℓ pair art jH s₀ sH γH γG c →
      CentralizerLeTorus F K (choiceWithTorus a₀ c.inclusion c.isMaximal) c.image

/-- Langlands–Shelstad §3.2 with Lemma 2.3.A, quasi-split `G`: for admissible choices `c` for
`(γ_H, γ_G)`, every value `v` of `Δ_I(γ_H, γ_G)` for the torus, `a`-data and `s_T` of `c` is the
factor `deltaI` used in `deltaZero`. -/
def DeltaIChoiceValueEqStatement : Prop :=
  ∀ (F K : Type u) [Field F] [Field K] [Algebra F K] [CharZero F] [Fact (Nonempty (F ≃+* ℝ) ∨ Nonempty (F ≃+* ℂ))] [IsSepClosure F K]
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
    TransferFactor.Weil.IsQuasiSplitTransferData D q a₀ dsc dG dH ℓ pair art jH s₀ sH →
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
  ∀ (F K : Type u) [Field F] [Field K] [Algebra F K] [CharZero F] [Fact (Nonempty (F ≃+* ℝ) ∨ Nonempty (F ≃+* ℂ))] [IsSepClosure F K]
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
    TransferFactor.Weil.IsQuasiSplitTransferData D q a₀ dsc dG dH ℓ pair art jH s₀ sH →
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
  ∀ (F K : Type u) [Field F] [Field K] [Algebra F K] [CharZero F] [Fact (Nonempty (F ≃+* ℝ) ∨ Nonempty (F ≃+* ℂ))] [IsSepClosure F K]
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
    TransferFactor.Weil.IsQuasiSplitTransferData D q a₀ dsc dG dH ℓ pair art jH s₀ sH →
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
  ∀ (F K : Type u) [Field F] [Field K] [Algebra F K] [CharZero F] [Fact (Nonempty (F ≃+* ℝ) ∨ Nonempty (F ≃+* ℂ))] [IsSepClosure F K]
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
    TransferFactor.Weil.IsQuasiSplitTransferData D q a₀ dsc dG dH ℓ pair art jH s₀ sH →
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

/-- For quasi-split `G`, data satisfying `TransferFactor.Weil.IsQuasiSplitTransferData`, a strongly regular
`γ_G ∈ G(F)` and an admissible choice `c` for `(γ_H, γ_G)`, the centralizer of `γ_H` in `H(K)`
lies in `T_H(K)`: `γ_H` is strongly regular in `H` (it is strongly `G`-regular, LS §1.3). -/
def EndoscopicCentralizerLeTorusStatement : Prop :=
  ∀ (F K : Type u) [Field F] [Field K] [Algebra F K] [CharZero F] [Fact (Nonempty (F ≃+* ℝ) ∨ Nonempty (F ≃+* ℂ))] [IsSepClosure F K]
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
    TransferFactor.Weil.IsQuasiSplitTransferData D q a₀ dsc dG dH ℓ pair art jH s₀ sH →
    ∀ (γH : affinePoints H (CommAlgCat.of F F)) (γG : affinePoints G (CommAlgCat.of F F))
      (c : QuasiSplitChoice F K L G H),
      IsStronglyRegularPoint F K γG →
      IsQuasiSplitChoice D q a₀ dsc dG dH ℓ pair art jH s₀ sH γH γG c →
      CentralizerLeImage F K c.inclusionH γH

/-- For quasi-split `G`, data satisfying `TransferFactor.Weil.IsQuasiSplitTransferData`, a strongly regular `γ_G`
and admissible choices `c`, `c'` for `(γ_H, γ_G)` whose tori `T`, `T'` contain the centralizers
of `γ_T`, `γ_{T'}` in `G(K)` and whose tori `T_H`, `T'_H` contain the centralizer of `γ_H` in
`H(K)`: for all `h, h' ∈ G_sc(K)` with `h γ_G h⁻¹ = γ_T` and `h' γ_G h'⁻¹ = γ_{T'}` there are
isomorphisms `T ≅ T'`, `T_sc ≅ T'_sc` and `T_H ≅ T'_H` over `F` satisfying `IsChoiceTransport`
(LS, proof of Theorem 3.7.A: the two admissible embeddings differ by `Int(x)`, `x ∈ G_sc(K)`,
restricting to an `F`-isomorphism `T → T'`). -/
def DeltaZeroTorusTransportStatement : Prop :=
  ∀ (F K : Type u) [Field F] [Field K] [Algebra F K] [CharZero F] [Fact (Nonempty (F ≃+* ℝ) ∨ Nonempty (F ≃+* ℂ))] [IsSepClosure F K]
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
    TransferFactor.Weil.IsQuasiSplitTransferData D q a₀ dsc dG dH ℓ pair art jH s₀ sH →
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

/-- For quasi-split `G`, data satisfying `TransferFactor.Weil.IsQuasiSplitTransferData`, a strongly regular
`γ_G` and admissible choices `c`, `c'` for `(γ_H, γ_G)` satisfying the centralizer conditions of
`DeltaZeroTorusTransportStatement`, and isomorphisms `φ`, `φ_sc`, `ψ` satisfying
`IsChoiceTransport`: there are `a`-data, χ-data, `s_T`, root data with bases, an embedding
`T̂ → Ĝ` and root homomorphisms for the embedding data of `c'` such that `c'` with these fields
is admissible, `Δ_II` and `Δ_IV` are those of `c` (LS Lemma 3.3.B, §3.6), every product
`Δ_I Δ_III₁` of values for `c` is such a product for the new choices (LS Lemmas 3.2.B and 3.4.A),
and every value of `Δ_III₂` for `c` is a value for the new choices (the remark before LS
Lemma 3.5.A). -/
def DeltaZeroAlongTransportStatement : Prop :=
  ∀ (F K : Type u) [Field F] [Field K] [Algebra F K] [CharZero F] [Fact (Nonempty (F ≃+* ℝ) ∨ Nonempty (F ≃+* ℂ))] [IsSepClosure F K]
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
    TransferFactor.Weil.IsQuasiSplitTransferData D q a₀ dsc dG dH ℓ pair art jH s₀ sH →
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
  ∀ (F K : Type u) [Field F] [Field K] [Algebra F K] [CharZero F] [Fact (Nonempty (F ≃+* ℝ) ∨ Nonempty (F ≃+* ℂ))] [IsSepClosure F K]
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
    TransferFactor.Weil.IsQuasiSplitTransferData D q a₀ dsc dG dH ℓ pair art jH s₀ sH →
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
  ∀ (F K : Type u) [Field F] [Field K] [Algebra F K] [CharZero F] [Fact (Nonempty (F ≃+* ℝ) ∨ Nonempty (F ≃+* ℂ))] [IsSepClosure F K]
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
    TransferFactor.Weil.IsQuasiSplitTransferData D q a₀ dsc dG dH ℓ pair art jH s₀ sH →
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
  ∀ (F K : Type u) [Field F] [Field K] [Algebra F K] [CharZero F] [Fact (Nonempty (F ≃+* ℝ) ∨ Nonempty (F ≃+* ℂ))] [IsSepClosure F K]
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
    TransferFactor.Weil.IsQuasiSplitTransferData D q a₀ dsc dG dH ℓ pair art jH s₀ sH →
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
  ∀ (F K : Type u) [Field F] [Field K] [Algebra F K] [CharZero F] [Fact (Nonempty (F ≃+* ℝ) ∨ Nonempty (F ≃+* ℂ))] [IsSepClosure F K]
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
    TransferFactor.Weil.IsQuasiSplitTransferData D q a₀ dsc dG dH ℓ pair art jH s₀ sH →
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
  ∀ (F K : Type u) [Field F] [Field K] [Algebra F K] [CharZero F] [Fact (Nonempty (F ≃+* ℝ) ∨ Nonempty (F ≃+* ℂ))] [IsSepClosure F K]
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
    TransferFactor.Weil.IsQuasiSplitTransferData D q a₀ dsc dG dH ℓ pair art jH s₀ sH →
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
  ∀ (F K : Type u) [Field F] [Field K] [Algebra F K] [CharZero F] [Fact (Nonempty (F ≃+* ℝ) ∨ Nonempty (F ≃+* ℂ))] [IsSepClosure F K]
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
    TransferFactor.Weil.IsQuasiSplitTransferData D q a₀ dsc dG dH ℓ pair art jH s₀ sH →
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

end Langlands.Endoscopy.TransferFactor.Arch.Weil

end

section

namespace Langlands.Endoscopy.TransferFactor.Arch.Weil

universe u

/-- Langlands–Shelstad §2.6 and §3.5, quasi-split `G`, data of `TransferFactor.Weil.IsQuasiSplitTransferData`:
if the χ-data embeddings are coherent on both sides at admissible choices, then the function `a`
of `Δ_III₂` is a cocycle with a well-defined class, and `deltaIIITwo` is the only value of
`Δ_III₂`. -/
def DeltaIIITwoFromCoherenceStatement : Prop :=
  Weil.DeltaIIITwoChoiceCoherenceStatement.{u} →
    Weil.DeltaIIITwoChoiceCocycleClassStatement.{u} ∧ Weil.DeltaIIITwoChoiceValueEqStatement.{u}

end Langlands.Endoscopy.TransferFactor.Arch.Weil

end

section

set_option backward.isDefEq.respectTransparency false

open CategoryTheory AlgebraicGeometry Langlands.GroupScheme
open Langlands.Endoscopy.LocalDuality Langlands.Endoscopy.Data Langlands.Endoscopy.Parameter
open scoped CategoryTheory.MonObj

namespace Langlands.Endoscopy.TransferFactor.Arch.Weil

universe u

/-- For quasi-split `G`, data satisfying `TransferFactor.Weil.IsQuasiSplitTransferData`, a strongly regular `γ_G`,
admissible choices `c`, `c'` for `(γ_H, γ_G)` satisfying the centralizer conditions of
`Weil.DeltaZeroTorusTransportStatement`, and isomorphisms `φ : T ≅ T'`, `φ_sc`, `ψ` satisfying
`IsChoiceTransport`: carry the `a`-data of `c` to `T'` by `α' ↦ a_{α' ∘ φ}` and `s_T` to
`s_T ∘ φ⁻¹ ∈ Hom(X_*(T'), ℂ^×)`. Then for all values `v₁` of `Δ_I` and `v₃` of `Δ_III₁` for `c`
there are values `v₁'` of `Δ_I` and `v₃'` of `Δ_III₁` for `T'` with these `a`-data and this `s_T`
such that `v₁' v₃' = v₁ v₃` (LS Lemmas 3.2.B and 3.4.A). -/
def DeltaIDeltaIIIOneTransportStatement : Prop :=
  ∀ (F K : Type u) [Field F] [Field K] [Algebra F K] [CharZero F] [Fact (Nonempty (F ≃+* ℝ) ∨ Nonempty (F ≃+* ℂ))] [IsSepClosure F K]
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
    TransferFactor.Weil.IsQuasiSplitTransferData D q a₀ dsc dG dH ℓ pair art jH s₀ sH →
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
      ∀ v₁ v₃ : ℂˣ,
        IsDeltaIValue F K (choiceWithTorus a₀ c.inclusion c.isMaximal) dsc c.aData c.sT v₁ →
        IsDeltaIIIOneValue F K (choiceWithTorus a₀ c.inclusion c.isMaximal) γG c.image c.sT v₃ →
        ∃ v₁' v₃' : ℂˣ,
          IsDeltaIValue F K (choiceWithTorus a₀ c'.inclusion c'.isMaximal) dsc
              (fun α => c.aData ((CommGroupScheme.baseChange (algebraBaseMap F K)).map φ.hom ≫ α))
              (c.sT.comp (cocharacterMap F K φ.inv).toMultiplicative) v₁' ∧
            IsDeltaIIIOneValue F K (choiceWithTorus a₀ c'.inclusion c'.isMaximal) γG c'.image
              (c.sT.comp (cocharacterMap F K φ.inv).toMultiplicative) v₃' ∧
            v₁' * v₃' = v₁ * v₃

/-- The step `Weil.DeltaZeroAlongTransportStatement` of the transport step of Langlands–Shelstad
Theorem 3.7.A follows from the transport of `Δ_I Δ_III₁`
(`Weil.DeltaIDeltaIIIOneTransportStatement`) and from
`Weil.DeltaIIITwoChoiceCocycleClassStatement`, whose first part says that the functions `a` of LS
§3.5 for admissible choices are 1-cocycles of `W` in `T̂`. -/
def DeltaZeroAlongTransportReductionStatement : Prop :=
  Weil.DeltaIDeltaIIIOneTransportStatement.{u} →
    Weil.DeltaIIITwoChoiceCocycleClassStatement.{u} → Weil.DeltaZeroAlongTransportStatement.{u}

end Langlands.Endoscopy.TransferFactor.Arch.Weil

end

section

set_option backward.isDefEq.respectTransparency false

open CategoryTheory AlgebraicGeometry Langlands.GroupScheme
open Langlands.Endoscopy.LocalDuality Langlands.Endoscopy.Data Langlands.Endoscopy.Parameter

namespace Langlands.Endoscopy.TransferFactor.Arch.Weil

universe u

/-- Langlands–Shelstad §2.6, quasi-split `G`, data of `TransferFactor.Weil.IsQuasiSplitTransferData`, at
admissible choices `c` for `(γ_H, γ_G)`: the root pairing `c.rootDatum` is reduced, and the
Γ-splitting `(c.base, c.dualTorus, c.rootHom)` of `ᴸG = L.group` is the splitting of a pinned
complex dual group `Ĝ_c` of `(c.rootDatum, c.base)` realized in `L`: the torus embedding of `Ĝ_c`
is `c.dualTorus`, and its simple root homomorphisms agree with `c.rootHom` on the simple roots.
Likewise `c.rootDatumH` is reduced and `(c.baseH, c.dualTorus, c.rootHomH)` is the splitting of a
pinned complex dual group of `(c.rootDatumH, c.baseH)` realized in `𝓗 = D.group`. -/
def DeltaIIITwoChoicePinnedStatement : Prop :=
  ∀ (F K : Type u) [Field F] [Field K] [Algebra F K] [CharZero F] [Fact (Nonempty (F ≃+* ℝ) ∨ Nonempty (F ≃+* ℂ))] [IsSepClosure F K]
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
    TransferFactor.Weil.IsQuasiSplitTransferData D q a₀ dsc dG dH ℓ pair art jH s₀ sH →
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

/-- Langlands–Shelstad §§2.1, 2.5–2.6, quasi-split `G`, data of `TransferFactor.Weil.IsQuasiSplitTransferData`:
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

end Langlands.Endoscopy.TransferFactor.Arch.Weil

end

section

set_option backward.isDefEq.respectTransparency false

open CategoryTheory AlgebraicGeometry Langlands.GroupScheme
open Langlands.Endoscopy.LocalDuality Langlands.Endoscopy.Data Langlands.Endoscopy.Parameter
open scoped CategoryTheory.MonObj

namespace Langlands.Endoscopy.TransferFactor.Arch

namespace Weil

universe u

/-- Langlands–Shelstad (2.6.1), (2.6.2) for admissible choices, quasi-split `G` and strongly
regular `γ_G`, for the fixed data of `TransferFactor.Weil.IsQuasiSplitTransferData`: when admissible choices `c`
for `(γ_H, γ_G)` are changed only in `s_T`, the bases of the root data, the embedding `T̂ → Ĝ` and
the simple root homomorphisms, and the changed choices are admissible, there are conjugators
(`IsSplittingChangeConjugator`) from the Γ-splitting `(c.dualTorus, c.base, c.rootHom, s₀)` of
`ᴸG = L.group` to the new one and from the Γ-splitting `(c.dualTorus, c.baseH, c.rootHomH, sH)`
of `𝓗 = D.group` to the new one, for the χ-data `c.weilChi`. -/
def SplittingChangeConjugatorStatement : Prop :=
  ∀ (F K : Type u) [Field F] [Field K] [Algebra F K] [CharZero F] [Fact (Nonempty (F ≃+* ℝ) ∨ Nonempty (F ≃+* ℂ))] [IsSepClosure F K]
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
    TransferFactor.Weil.IsQuasiSplitTransferData D q a₀ dsc dG dH ℓ pair art jH s₀ sH →
    ∀ (γH : affinePoints H (CommAlgCat.of F F)) (γG : affinePoints G (CommAlgCat.of F F))
      (c : QuasiSplitChoice F K L G H)
      (sT : Multiplicative (cocharacterLattice
        ((CommGroupScheme.baseChange (algebraBaseMap F K)).obj c.torus)) →* ℂˣ)
      (base : c.rootDatum.Base) (baseH : c.rootDatumH.Base)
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
          sT := sT, base := base, baseH := baseH, dualTorus := dualTorus, rootHom := rootHom,
          rootHomH := rootHomH } →
      (∃ (h : ComplexGL L.n) (gc : W → Multiplicative (cocharacterLattice
          ((CommGroupScheme.baseChange (algebraBaseMap F K)).obj c.torus)) →* ℂˣ),
        IsSplittingChangeConjugator L.group c.rootDatum c.base base
          (characterLattice.galoisRepresentation F K c.torus)
          (cocharacterLattice.galoisRepresentation F K c.torus) q c.weilChi c.dualTorus
          dualTorus c.rootHom rootHom s₀ h gc) ∧
      ∃ (h : ComplexGL L.n) (gc : W → Multiplicative (cocharacterLattice
          ((CommGroupScheme.baseChange (algebraBaseMap F K)).obj c.torus)) →* ℂˣ),
        IsSplittingChangeConjugator D.group c.rootDatumH c.baseH baseH
          (characterLattice.galoisRepresentation F K c.torus)
          (cocharacterLattice.galoisRepresentation F K c.torus) q c.weilChi c.dualTorus
          dualTorus c.rootHomH rootHomH sH h gc

/-- The splitting step of Langlands–Shelstad's proof of Theorem 3.7.A (for the fixed data of
`TransferFactor.Weil.IsQuasiSplitTransferData`) follows from the uniqueness of the value of `Δ_III₂` at
admissible choices, the cocycle class statement for the cocycle `a` of §3.5 and the existence of
conjugators between the Γ-splittings of admissible choices. -/
def DeltaZeroSplittingChangeReductionStatement : Prop :=
  DeltaIIITwoChoiceValueEqStatement.{u} → DeltaIIITwoChoiceCocycleClassStatement.{u} →
    SplittingChangeConjugatorStatement.{u} → DeltaZeroSplittingChangeStatement.{u}

end Weil

end Langlands.Endoscopy.TransferFactor.Arch

end

section

set_option backward.isDefEq.respectTransparency false

open CategoryTheory AlgebraicGeometry Langlands.GroupScheme
open Langlands.Endoscopy.LocalDuality Langlands.Endoscopy.Data Langlands.Endoscopy.Parameter
open scoped CategoryTheory.MonObj

namespace Langlands.Endoscopy.TransferFactor.Arch.Weil

universe u

/-- Langlands–Shelstad (2.6.1), (2.6.2) for admissible choices, quasi-split `G` and strongly
regular `γ_G`, for the fixed data of `TransferFactor.Weil.IsQuasiSplitTransferData`. Let admissible choices `c`
for `(γ_H, γ_G)` be changed only in `s_T`, the bases of the root data, the embedding `T̂ → Ĝ` and
the simple root homomorphisms, with the changed choices admissible. Then on the side of
`ᴸG = L.group`, the root pairing `c.rootDatum` is reduced, and there are a lift
`δ : Γ → Aut(c.rootDatum)` of the Galois action on the cocharacters, an element `g` and a Weyl
element `ω` such that

* the Γ-splittings `(c.dualTorus, c.base, c.rootHom, s₀)` and `(dualTorus, base, rootHom, s₀)`
  carry twist data for `δ`;
* `(g, ω)` carries the first pinning to the second (`IsPinningTransport`);
* `g` commutes with every `s₀(w)`.

The same holds on the side of `𝓗 = D.group`, for `c.rootDatumH`, the Γ-splittings
`(c.dualTorus, c.baseH, c.rootHomH, sH)`, `(dualTorus, baseH, rootHomH, sH)` and the section
`sH`. -/
def SplittingChangeTransportStatement : Prop :=
  ∀ (F K : Type u) [Field F] [Field K] [Algebra F K] [CharZero F] [Fact (Nonempty (F ≃+* ℝ) ∨ Nonempty (F ≃+* ℂ))] [IsSepClosure F K]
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
    TransferFactor.Weil.IsQuasiSplitTransferData D q a₀ dsc dG dH ℓ pair art jH s₀ sH →
    ∀ (γH : affinePoints H (CommAlgCat.of F F)) (γG : affinePoints G (CommAlgCat.of F F))
      (c : QuasiSplitChoice F K L G H)
      (sT : Multiplicative (cocharacterLattice
        ((CommGroupScheme.baseChange (algebraBaseMap F K)).obj c.torus)) →* ℂˣ)
      (base : c.rootDatum.Base) (baseH : c.rootDatumH.Base)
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
          sT := sT, base := base, baseH := baseH, dualTorus := dualTorus, rootHom := rootHom,
          rootHomH := rootHomH } →
      (∃ (_ : c.rootDatum.IsReduced) (δ : (K ≃ₐ[F] K) →* RootPairing.Aut c.rootDatum)
          (g : ComplexGL L.n) (ω : c.rootDatum.weylGroup),
        DualTits.TwistData L.group c.rootDatum c.base
            (cocharacterLattice.galoisRepresentation F K c.torus) δ q c.dualTorus c.rootHom s₀ ∧
          DualTits.TwistData L.group c.rootDatum base
            (cocharacterLattice.galoisRepresentation F K c.torus) δ q dualTorus rootHom s₀ ∧
          Cover.CanonicalEmbedding.IsPinningTransport L.group c.rootDatum c.base base
            c.dualTorus dualTorus c.rootHom rootHom g ω ∧
          ∀ w, s₀ w = g * s₀ w * g⁻¹) ∧
      ∃ (_ : c.rootDatumH.IsReduced) (δ : (K ≃ₐ[F] K) →* RootPairing.Aut c.rootDatumH)
          (g : ComplexGL L.n) (ω : c.rootDatumH.weylGroup),
        DualTits.TwistData D.group c.rootDatumH c.baseH
            (cocharacterLattice.galoisRepresentation F K c.torus) δ q c.dualTorus c.rootHomH sH ∧
          DualTits.TwistData D.group c.rootDatumH baseH
            (cocharacterLattice.galoisRepresentation F K c.torus) δ q dualTorus rootHomH sH ∧
          Cover.CanonicalEmbedding.IsPinningTransport D.group c.rootDatumH c.baseH baseH
            c.dualTorus dualTorus c.rootHomH rootHomH g ω ∧
          ∀ w, sH w = g * sH w * g⁻¹

/-- Langlands–Shelstad (2.6.1), (2.6.2): the transports of pinnings of
`Weil.SplittingChangeTransportStatement` give the conjugators between the Γ-splittings of
`Weil.SplittingChangeConjugatorStatement`. -/
def SplittingChangeConjugatorOfTransportStatement : Prop :=
  SplittingChangeTransportStatement.{u} → SplittingChangeConjugatorStatement.{u}

end Langlands.Endoscopy.TransferFactor.Arch.Weil

end

section

set_option backward.isDefEq.respectTransparency false

open CategoryTheory AlgebraicGeometry Langlands.GroupScheme
open Langlands.Endoscopy.LocalDuality Langlands.Endoscopy.Data Langlands.Endoscopy.Parameter

namespace Langlands.Endoscopy.TransferFactor.Arch.Weil

universe u

/-- Langlands–Shelstad §2.1 and §2.6, quasi-split `G`, data of `TransferFactor.Weil.IsQuasiSplitTransferData`, at
admissible choices `c` for `(γ_H, γ_G)`: for the Γ-splitting `(c.base, c.dualTorus, c.rootHom)`
of `ᴸG = L.group` with the root pairing `c.rootDatum`, and for the Γ-splitting
`(c.baseH, c.dualTorus, c.rootHomH)` of `𝓗 = D.group` with the root pairing `c.rootDatumH`, the
root pairing is reduced, the simple dual Tits representatives exist uniquely and satisfy the braid
relations (`DualTits.SimpleLifts`), and the dual Tits representatives are rigid
(`IsDualTitsRigid`). -/
def DeltaIIITwoChoiceTitsStatement : Prop :=
  ∀ (F K : Type u) [Field F] [Field K] [Algebra F K] [CharZero F] [Fact (Nonempty (F ≃+* ℝ) ∨ Nonempty (F ≃+* ℂ))] [IsSepClosure F K]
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
    TransferFactor.Weil.IsQuasiSplitTransferData D q a₀ dsc dG dH ℓ pair art jH s₀ sH →
    ∀ (γH : affinePoints H (CommAlgCat.of F F)) (γG : affinePoints G (CommAlgCat.of F F))
      (c : QuasiSplitChoice F K L G H),
      IsStronglyRegularPoint F K γG →
      IsQuasiSplitChoice D q a₀ dsc dG dH ℓ pair art jH s₀ sH γH γG c →
      (c.rootDatum.IsReduced ∧ DualTits.SimpleLifts L.group c.base c.dualTorus c.rootHom ∧
          IsDualTitsRigid L.group c.rootDatum c.base c.dualTorus c.rootHom) ∧
        c.rootDatumH.IsReduced ∧ DualTits.SimpleLifts D.group c.baseH c.dualTorus c.rootHomH ∧
          IsDualTitsRigid D.group c.rootDatumH c.baseH c.dualTorus c.rootHomH

end Langlands.Endoscopy.TransferFactor.Arch.Weil

end

section

set_option backward.isDefEq.respectTransparency false

open CategoryTheory AlgebraicGeometry Langlands.GroupScheme
open Langlands.Endoscopy.LocalDuality Langlands.Endoscopy.Data Langlands.Endoscopy.Parameter

namespace Langlands.Endoscopy.TransferFactor.Arch.Weil

universe u

/-- Langlands–Shelstad §2.1, quasi-split `G`, data of `TransferFactor.Weil.IsQuasiSplitTransferData`: the
existence, uniqueness and braid relations of the simple dual Tits elements of pinned dual groups,
and the realization of the splittings of admissible choices by pinned dual groups
(`DeltaIIITwoChoicePinnedStatement`), give the Tits facts at admissible choices on both sides
(`DeltaIIITwoChoiceTitsStatement`: reduced root pairing, `DualTits.SimpleLifts` and
`IsDualTitsRigid`). -/
def DeltaIIITwoChoiceTitsFromPinnedStatement : Prop :=
  Cover.PinnedDualGroup.SimpleTitsExistsStatement.{u, u, u} →
    Cover.PinnedDualGroup.SimpleTitsUniqueStatement.{u, u, u} →
    Cover.PinnedDualGroup.BraidStatement.{u, u, u} →
    DeltaIIITwoChoicePinnedStatement.{u} → DeltaIIITwoChoiceTitsStatement.{u}

end Langlands.Endoscopy.TransferFactor.Arch.Weil

end

section

set_option backward.isDefEq.respectTransparency false

open CategoryTheory AlgebraicGeometry Langlands.GroupScheme
open Langlands.Endoscopy.LocalDuality Langlands.Endoscopy.Data Langlands.Endoscopy.Parameter
open scoped CategoryTheory.MonObj

namespace Langlands.Endoscopy.TransferFactor.Arch.Weil

universe u

/-- For data satisfying `TransferFactor.Weil.IsQuasiSplitTransferData`: for every root index `j` of the pinning
of `H` there is a root index `i` of the pinning of `G` such that `ℓ` carries the coroot `β_j^∨` of
`H` to the coroot `α_i^∨` of `G`, and `⟨α_i, ℓ y⟩ = ⟨β_j, y⟩` for every cocharacter `y` of the
pinned torus of `H`. Dually: `Ĥ ⊆ Ĝ` share the maximal torus `T̂_H = T̂`, every root of `Ĥ` with
respect to it is a root of `Ĝ`, and its coroot in `Ĥ` is its coroot in `Ĝ` (LS §1.2–1.3). -/
def EndoscopicRootCorrespondenceStatement : Prop :=
  ∀ (F K : Type u) [Field F] [Field K] [Algebra F K] [CharZero F] [Fact (Nonempty (F ≃+* ℝ) ∨ Nonempty (F ≃+* ℂ))] [IsSepClosure F K]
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
    TransferFactor.Weil.IsQuasiSplitTransferData D q a₀ dsc dG dH ℓ pair art jH s₀ sH →
    ∀ j : dH.toSplitPinning.rootIndex, ∃ i : dG.toSplitPinning.rootIndex,
      ℓ (dH.toSplitPinning.rootDatum.coroot j) = dG.toSplitPinning.rootDatum.coroot i ∧
      ∀ y : cocharacterLattice dH.toSplitPinning.torus,
        dG.toSplitPinning.rootDatum.toLinearMap (dG.toSplitPinning.rootDatum.root i) (ℓ y) =
          dH.toSplitPinning.rootDatum.toLinearMap (dH.toSplitPinning.rootDatum.root j) y

/-- `EndoscopicRootCorrespondenceStatement` implies the transport of tori
`Weil.DeltaZeroTorusTransportStatement` (LS, proof of Theorem 3.7.A). -/
def DeltaZeroTorusTransportReductionStatement : Prop :=
  EndoscopicRootCorrespondenceStatement.{u} → DeltaZeroTorusTransportStatement.{u}

end Langlands.Endoscopy.TransferFactor.Arch.Weil

end

section

set_option backward.isDefEq.respectTransparency false

open CategoryTheory AlgebraicGeometry Langlands.GroupScheme
open Langlands.Endoscopy.LocalDuality Langlands.Endoscopy.Data Langlands.Endoscopy.Parameter

namespace Langlands.Endoscopy.TransferFactor.Arch.Weil

universe u

/-- Langlands–Shelstad §1.3, quasi-split `G`, data of `TransferFactor.Weil.IsQuasiSplitTransferData`, at
admissible choices `c` for `(γ_H, γ_G)`: the admissible embedding identifies the root data. There
are an equivalence `e_G` of the flipped root datum of the pinning `dG` with `c.rootDatum.flip` such
that `c.dualTorus t = jH (t ∘ e_G ∘ ℓ)`, and an equivalence `e_H` of the flipped root datum of the
pinning `dH` with `c.rootDatumH.flip` such that `c.dualTorus t = jH (t ∘ e_H)`, for
`t ∈ T̂ = Hom(X_*(T_K), ℂ^×)`. -/
def DeltaIIITwoChoiceRootDatumStatement : Prop :=
  ∀ (F K : Type u) [Field F] [Field K] [Algebra F K] [CharZero F] [Fact (Nonempty (F ≃+* ℝ) ∨ Nonempty (F ≃+* ℂ))] [IsSepClosure F K]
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
    TransferFactor.Weil.IsQuasiSplitTransferData D q a₀ dsc dG dH ℓ pair art jH s₀ sH →
    ∀ (γH : affinePoints H (CommAlgCat.of F F)) (γG : affinePoints G (CommAlgCat.of F F))
      (c : QuasiSplitChoice F K L G H),
      IsStronglyRegularPoint F K γG →
      IsQuasiSplitChoice D q a₀ dsc dG dH ℓ pair art jH s₀ sH γH γG c →
      (∃ eG : RootPairing.Equiv dG.toSplitPinning.rootDatum.flip c.rootDatum.flip,
        ∀ t, c.dualTorus t = jH (t.comp (eG.weightMap.toAddMonoidHom.comp ℓ).toMultiplicative)) ∧
      ∃ eH : RootPairing.Equiv dH.toSplitPinning.rootDatum.flip c.rootDatumH.flip,
        ∀ t, c.dualTorus t = jH (t.comp eH.weightMap.toAddMonoidHom.toMultiplicative)

/-- Langlands–Shelstad §§1.3, 2.6, quasi-split `G`, data of `TransferFactor.Weil.IsQuasiSplitTransferData`: the
repinning of pinned dual groups along a splitting of their torus
(`Cover.PinnedDualGroup.RepinStatement`) and the identification of the root data of admissible
choices with those of the pinnings (`DeltaIIITwoChoiceRootDatumStatement`) give the realization of
the splittings of admissible choices by pinned dual groups (`DeltaIIITwoChoicePinnedStatement`). -/
def DeltaIIITwoChoicePinnedFromRepinStatement : Prop :=
  Cover.PinnedDualGroup.RepinStatement.{u, u, u} → DeltaIIITwoChoiceRootDatumStatement.{u} →
    DeltaIIITwoChoicePinnedStatement.{u}

end Langlands.Endoscopy.TransferFactor.Arch.Weil

end

section

set_option backward.isDefEq.respectTransparency false

open CategoryTheory AlgebraicGeometry Langlands.GroupScheme
open Langlands.Endoscopy.LocalDuality Langlands.Endoscopy.Data Langlands.Endoscopy.Parameter

namespace Langlands.Endoscopy.TransferFactor.Arch.Weil

universe u

/-- Langlands–Shelstad §2.6, quasi-split `G`, data of `TransferFactor.Weil.IsQuasiSplitTransferData`, at admissible
choices `c` for `(γ_H, γ_G)`: the Γ-splitting `(c.base, c.dualTorus, c.rootHom)` of `ᴸG = L.group`
is the pinning of a pinned complex dual group of `(c.rootDatum, c.base)` realized in `L`, for which
`s₀` is a pinned Weil section: its torus embedding is `c.dualTorus` and its simple root
homomorphisms are those of `c.rootHom`. Likewise the Γ-splitting `(c.baseH, c.dualTorus,
c.rootHomH)` of `𝓗 = D.group` is the pinning of a pinned complex dual group of
`(c.rootDatumH, c.baseH)` realized in `𝓗`, for which `sH` is a pinned Weil section. -/
def ChoiceSplittingRealizationStatement : Prop :=
  ∀ (F K : Type u) [Field F] [Field K] [Algebra F K] [CharZero F] [Fact (Nonempty (F ≃+* ℝ) ∨ Nonempty (F ≃+* ℂ))] [IsSepClosure F K]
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
    (hD : TransferFactor.Weil.IsQuasiSplitTransferData D q a₀ dsc dG dH ℓ pair art jH s₀ sH)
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

end Langlands.Endoscopy.TransferFactor.Arch.Weil

end

section

set_option backward.isDefEq.respectTransparency false

open CategoryTheory AlgebraicGeometry Langlands.GroupScheme
open Langlands.Endoscopy.LocalDuality Langlands.Endoscopy.Data Langlands.Endoscopy.Parameter

namespace Langlands.Endoscopy.TransferFactor.Arch.Weil

universe u

/-- Langlands–Shelstad §2.6, quasi-split `G`, data of `TransferFactor.Weil.IsQuasiSplitTransferData`, at
admissible choices `c` for `(γ_H, γ_G)` with `γ_G` strongly regular: the Γ-splitting
`(c.base, c.dualTorus, c.rootHom)` of `ᴸG = L.group` is the pinning of a pinned complex dual group
of `(c.rootDatum, c.base)` realized in `L`, for which `s₀` is a pinned Weil section: its torus
embedding is `c.dualTorus` and its simple root homomorphisms are those of `c.rootHom`. Likewise
the Γ-splitting `(c.baseH, c.dualTorus, c.rootHomH)` of `𝓗 = D.group` is the pinning of a pinned
complex dual group of `(c.rootDatumH, c.baseH)` realized in `𝓗`, for which `sH` is a pinned Weil
section. This is `Weil.ChoiceSplittingRealizationStatement` with the added hypothesis
`IsStronglyRegularPoint F K γG`. -/
def RegularChoiceSplittingRealizationStatement : Prop :=
  ∀ (F K : Type u) [Field F] [Field K] [Algebra F K] [CharZero F] [Fact (Nonempty (F ≃+* ℝ) ∨ Nonempty (F ≃+* ℂ))] [IsSepClosure F K]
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
    (hD : TransferFactor.Weil.IsQuasiSplitTransferData D q a₀ dsc dG dH ℓ pair art jH s₀ sH)
    (γH : affinePoints H (CommAlgCat.of F F)) (γG : affinePoints G (CommAlgCat.of F F))
    (c : QuasiSplitChoice F K L G H),
    IsStronglyRegularPoint F K γG →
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

/-- Langlands–Shelstad (2.6.1), (2.6.2): unique simple Tits elements for the Γ-splittings of
admissible choices, the conjugacy of pinnings stable under a Weil section, the existence of simple
Tits elements in pinned dual groups and the realization of the Γ-splittings of admissible choices
at strongly regular `γ_G` as pinnings of pinned dual groups together give
`Weil.SplittingChangeTransportStatement`. -/
def SplittingChangeTransportReductionStatement : Prop :=
  DeltaIIITwoChoiceTitsStatement.{u} →
    Cover.PinnedDualGroup.SplittingConjugacyStatement.{u, u, u} →
    Cover.PinnedDualGroup.SimpleTitsExistsStatement.{u, u, u} →
    RegularChoiceSplittingRealizationStatement.{u} →
    SplittingChangeTransportStatement.{u}

end Langlands.Endoscopy.TransferFactor.Arch.Weil

end

section

namespace Langlands.Endoscopy.TransferFactor.Arch.Weil

universe u

/-- Langlands–Shelstad §2.6, quasi-split `G`, data of `TransferFactor.Weil.IsQuasiSplitTransferData`, at
admissible choices with strongly regular `γ_G`. `Weil.DeltaIIITwoChoicePinnedStatement` gives
pinned dual groups whose splittings are the Γ-splittings of the choice. By
`Cover.PinnedDualGroup.PinnedConjugationStatement`, `s₀` and `sH` are pinned Weil sections for
these groups. Together the two statements give `Weil.RegularChoiceSplittingRealizationStatement`. -/
def ChoiceSplittingRealizationFromPinnedStatement : Prop :=
  Cover.PinnedDualGroup.PinnedConjugationStatement.{u, u, u} →
    DeltaIIITwoChoicePinnedStatement.{u} →
    RegularChoiceSplittingRealizationStatement.{u}

end Langlands.Endoscopy.TransferFactor.Arch.Weil

end
