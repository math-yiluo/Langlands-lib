import Langlands.Endoscopy.Cover.FiniteDescent

/-! # The quasi-split data of Langlands–Shelstad in the finite setting of the χ-data comparison

The Langlands–Shelstad data (`Langlands.Endoscopy.TransferFactor.Relative`) live over a
separable closure `K` of `F`; the comparison `ChiComparisonLaw` of the Langlands–Shelstad
χ-data embeddings with Kaletha's twist by a genuine character
(`Langlands.Endoscopy.Cover.ChiDataComparison`) lives over a finite Galois extension `E`, with a
continuous Weil action on `Gal(E/F)`, characters of `E^×` and an `E`-valued reciprocity map.
This module states the passage from the first setting to the second and back:

* `QuasiSplitCoverComparisonStatement`: for an admissible choice of Langlands–Shelstad data,
  the matrix parts of the χ-data embeddings on the `G` and `H` sides, the `Δ_III₂` cocycles and
  the values of `Δ_III₂` are the same for the data over `K` and for the data over `E` in the
  form of the comparison (the embeddings `classicalMap` of `ChiComparisonLaw`);
* `ChiComparisonWitnessStatement`: the output of `ChiComparisonLaw`, read on any family of
  matrix parts equivalent to the `classicalMap` witnesses;
* `DeltaIIITwoJointStatement`: the output of `ChiComparisonLaw` on the `G` and `H` sides
  together, for the matrix parts attached to a cocycle of `Δ_III₂`.
-/

noncomputable section

set_option backward.isDefEq.respectTransparency false

open CategoryTheory AlgebraicGeometry Langlands.GroupScheme
open Langlands.Endoscopy.TransferFactor Langlands.Endoscopy.Data Langlands.Endoscopy.Parameter
open Langlands.Endoscopy.LocalDuality Langlands.Endoscopy.Generic
open scoped CategoryTheory.MonObj

namespace Langlands.Endoscopy.Cover

universe u v w

/-- The L-group `𝓗` of an endoscopic datum, with the matrix size of `ᴸG`, as a matrix
L-group, given that its points over `1 ∈ W` form a connected set. -/
def _root_.Langlands.Endoscopy.Data.EndoscopicDatum.toMatrixLGroup {W : Type w} [Group W]
    [TopologicalSpace W] {L : TwistedMatrixLGroup W} {aL : W → ComplexGL L.n}
    (Dat : EndoscopicDatum L aL)
    (hconn : IsConnected ((fun g => (g, (1 : W))) ⁻¹' (Dat.group : Set (ComplexGL L.n × W)))) :
    MatrixLGroup W where
  n := L.n
  group := Dat.group
  connected := hconn

/-- **The Langlands–Shelstad data in the setting of the χ-data comparison** (LS §§2.6, 3.5,
3.7; Kaletha, *On L-embeddings and double covers of tori over local fields*, §4.1). Let `c` be
an admissible choice of auxiliary data of Langlands–Shelstad §3 over a separable closure `K` of
`F`, with the Weil group acting through `q : W → Gal(K/F)` with dense range for the Krull
topology, and let `E ⊆ K` be a finite Galois
extension of `F` splitting the torus `T` of `c`, with a topology on `E`. Over `E` take:

* a continuous `q_E : W → Gal(E/F)` whose underlying homomorphism is `finiteWeilMap F E K q`;
* an `E`-valued form `art_E` of `art` on the stabilizers of the roots (`IsArtinRestriction`);
* the χ-data on `W` of the comparison, `weilChi q_E art_E χ_E`, `w ↦ χ_E(α, art_E(w))`, with
  `χ_E` the restriction (`chiRestriction`) of the χ-data of `c` to `E^×`;
* isomorphisms `eX`, `eY` of the character and cocharacter lattices of `T_E` and `T_K`, with
  `eX` the extension of scalars, root pairings `P`, `P_H` over `E` identified by `eX`, `eY`
  with the root data of `c` for `G` and for `H` (`IsPairingTransport`), and bases `b`, `b_H`
  with the supports of those of `c`;
* the dual torus embedding `j_E = j ∘ dualTransport eY`, `j_E(t) = j(t ∘ eY⁻¹)`.

Then:

* on the `G` side (`ᴸG`, the simple root homomorphisms of `c`, `s₀`) and on the `H` side
  (`𝓗`, those of `c` for `H`, `s_H`), a matrix part `c_G`, respectively `c_H`, is the matrix
  part of a χ-data embedding for the data over `K` exactly when it is one for the data over `E`;
  on the `G` side over `E` these are the embeddings `classicalMap` of `ChiComparisonLaw`;
* a function `a : W → T̂_E` is a cocycle of LS §3.5 for the data over `E` exactly when its
  transport `dualTransport eY ∘ a` to `T̂_K` is one for the data over `K`;
* the values of `Δ_III₂` for the two settings are the same, the pairing with `T(F)` being
  transported along `dualTransport eY`. -/
def QuasiSplitCoverComparisonStatement : Prop :=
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
    (γH : affinePoints H (CommAlgCat.of F F)) (γG : affinePoints G (CommAlgCat.of F F))
    (c : QuasiSplitChoice F K L G H),
    IsQuasiSplitChoice D q a₀ dsc dG dH ℓ pair art jH s₀ sH γH γG c → DenseRange q →
    ∀ (E : IntermediateField F K) [FiniteDimensional F E] [IsGalois F E] [TopologicalSpace E],
    IsSplitTorus ((CommGroupScheme.baseChange (algebraBaseMap F E)).obj c.torus).toGrp →
    ∀ (qE : W →ₜ* (E ≃ₐ[F] E)), qE.toMonoidHom = finiteWeilMap F E K q →
    ∀ (artE : Subgroup W → W → Eˣ),
      IsArtinRestriction F E K q (characterLattice.galoisRepresentation F K c.torus)
        (rootFinset K c.inclusion) art artE →
    ∀ (eX : splitCharacters F E c.torus ≃+ splitCharacters F K c.torus)
      (eY : cocharacterLattice ((CommGroupScheme.baseChange (algebraBaseMap F E)).obj c.torus) ≃+
        cocharacterLattice ((CommGroupScheme.baseChange (algebraBaseMap F K)).obj c.torus))
      (P : SplitPairing F E c.torus (rootFinset K c.inclusion)) (b : P.Base)
      (PH : SplitPairing F E c.torus (rootFinsetFrom K c.inclusion c.inclusionH c.embedding))
      (bH : PH.Base),
      ⇑eX = characterExtension F E K c.torus →
      IsPairingTransport (finiteWeilMap F E K q) q
        (characterLattice.galoisRepresentation F E c.torus)
        (cocharacterLattice.galoisRepresentation F E c.torus)
        (characterLattice.galoisRepresentation F K c.torus)
        (cocharacterLattice.galoisRepresentation F K c.torus) P c.rootDatum eX eY →
      IsPairingTransport (finiteWeilMap F E K q) q
        (characterLattice.galoisRepresentation F E c.torus)
        (cocharacterLattice.galoisRepresentation F E c.torus)
        (characterLattice.galoisRepresentation F K c.torus)
        (cocharacterLattice.galoisRepresentation F K c.torus) PH c.rootDatumH eX eY →
      b.support = c.base.support → bH.support = c.baseH.support →
    let ρX := characterLattice.galoisRepresentation F K c.torus
    let ρY := cocharacterLattice.galoisRepresentation F K c.torus
    let ρXE := characterLattice.galoisRepresentation F E c.torus
    let χE := weilChi qE artE (chiRestriction F E K c.torus c.chi)
    let jE : SplitDual F E c.torus →* ComplexGL L.n := c.dualTorus.comp (dualTransport eY)
    (∀ cG : W → ComplexGL L.n,
      IsChiEmbedding L.group c.rootDatum c.base ρX ρY q c.weilChi c.dualTorus c.rootHom s₀ cG ↔
        IsChiEmbedding L.group P b ρXE (torusAction F E c.torus) qE.toMonoidHom χE jE
          c.rootHom s₀ cG) ∧
    (∀ cH : W → ComplexGL L.n,
      IsChiEmbedding D.group c.rootDatumH c.baseH ρX ρY q c.weilChi c.dualTorus c.rootHomH sH
          cH ↔
        IsChiEmbedding D.group PH bH ρXE (torusAction F E c.torus) qE.toMonoidHom χE jE
          c.rootHomH sH cH) ∧
    (∀ a : W → SplitDual F E c.torus,
      IsDeltaIIITwoCocycle D P b PH bH ρXE (torusAction F E c.torus) qE.toMonoidHom χE jE
          c.rootHom c.rootHomH s₀ sH a ↔
        IsDeltaIIITwoCocycle D c.rootDatum c.base c.rootDatumH c.baseH ρX ρY q c.weilChi
          c.dualTorus c.rootHom c.rootHomH s₀ sH fun w => dualTransport eY (a w)) ∧
    ∀ v : ℂˣ,
      IsDeltaIIITwoValue D c.rootDatum c.base c.rootDatumH c.baseH ρX ρY q (pair c.torus)
          (Abelianization.of c.image) c.weilChi c.dualTorus c.rootHom c.rootHomH s₀ sH v ↔
        IsDeltaIIITwoValue D P b PH bH ρXE (torusAction F E c.torus) qE.toMonoidHom
          (fun a => pair c.torus fun w => dualTransport eY (a w)) (Abelianization.of c.image)
          χE jE c.rootHom c.rootHomH s₀ sH v

/-- **The output of the comparison on given witnesses.** Let `ChiComparisonLaw` hold for data
over `E`, let `χ` be good χ-data (χ-data, continuous on the fields of definition) for the
roots, and let `Witness` be a family of matrix parts `c : W → GL_n(ℂ)` that are exactly the
matrix parts of the embeddings `classicalMap χ`. Then there is a genuine character `θ` with the
χ-data normalization of `χ` such that every witness is the matrix part on the Weil section
(`HasWeilMatrix`) of a twist of the canonical embedding by `θ` (`IsChiTwist`), the matrix part of
every such twist is a witness, and any two witnesses `c`, `c'` satisfy
`c'(w) = j(h) c(w) j(h)⁻¹` for one `h ∈ T̂`. -/
def ChiComparisonWitnessStatement : Prop :=
  ∀ (F E : Type u) [Field F] [Field E] [Algebra F E] [TopologicalSpace F] [TopologicalSpace E]
    (T : CommGroupScheme (Spec (CommRingCat.of F))) (I : Type v) [Fintype I]
    (G : GroupScheme (Spec (CommRingCat.of F))) [IsAffineHom G.X.hom] (i : T.toGrp ⟶ G)
    (D : CoverDatum F E T ↥(rootFinset E i)) (C : D.TitsSystem)
    (P : SplitPairing F E T I) (b : P.Base)
    (W : Type w) [Group W] [TopologicalSpace W] (q : W →ₜ* (E ≃ₐ[F] E))
    (art : Subgroup W → W → Eˣ) (L : MatrixLGroup W) (j : SplitDual F E T →* ComplexGL L.n)
    (x : I → Multiplicative ℂ →* ComplexGL L.n) (s : W → ComplexGL L.n)
    (p : D.Gauge) (f : weilPullback (C.cocycle p) q →ₜ* L.group),
    ChiComparisonLaw C P b q art L j x s p f →
    ∀ χ : splitCharacters F E T → Eˣ → ℂˣ,
      IsChiDatum (characterLattice.galoisRepresentation F E T) (rootFinset E i) χ ∧
        IsContinuousChiDatum (characterLattice.galoisRepresentation F E T) (rootFinset E i) χ →
    ∀ Witness : (W → ComplexGL L.n) → Prop,
      (∀ c, Witness c ↔ IsChiEmbedding L.group P b
        (characterLattice.galoisRepresentation F E T) (torusAction F E T) q.toMonoidHom
        (weilChi q art χ) j x s c) →
    ∃ θ, D.HasChiCharacter (χ ∘ Subtype.val) θ ∧
      (∀ c, Witness c → ∃ A ξ, IsChiTwist C q art L p f χ θ A ξ ∧ HasWeilMatrix q L j ξ c) ∧
      (∀ A ξ, IsChiTwist C q art L p f χ θ A ξ → ∃ c, Witness c ∧ HasWeilMatrix q L j ξ c) ∧
      ∀ c c', Witness c → Witness c' →
        ∃ h : SplitDual F E T, ∀ w, c' w = j h * c w * (j h)⁻¹

/-- **The comparison on the inputs of `Δ_III₂`.** Let `a` be a cocycle of LS §3.5
(`IsDeltaIIITwoCocycle`) for data over `E` in the form of the comparison: the χ-data on `W` are
`w ↦ χ(α, art(w))`, `W` acts through a continuous `q : W → Gal(E/F)`, and `ᴸG` and `𝓗` share
the dual torus embedding `j` on the same lattices. If `ChiComparisonLaw` holds on the `G` side
and on the `H` side (with `𝓗` as a matrix L-group, `EndoscopicDatum.toMatrixLGroup`) and `χ`
is good for the roots of both, then the matrix parts `c_G`, `c_H` attached to `a`, with
`c_H(w) = j(a(w)) c_G(w)`, are the matrix parts on the Weil section of twists of the canonical
embeddings for `G` and for `H`. -/
def DeltaIIITwoJointStatement : Prop :=
  ∀ (F E : Type u) [Field F] [Field E] [Algebra F E] [TopologicalSpace F] [TopologicalSpace E]
    (T : CommGroupScheme (Spec (CommRingCat.of F))) (J JH : Type v) [Fintype J] [Fintype JH]
    (G H : GroupScheme (Spec (CommRingCat.of F))) [IsAffineHom G.X.hom] [IsAffineHom H.X.hom]
    (iG : T.toGrp ⟶ G) (iH : T.toGrp ⟶ H)
    (DG : CoverDatum F E T ↥(rootFinset E iG)) (CG : DG.TitsSystem)
    (DH : CoverDatum F E T ↥(rootFinset E iH)) (CH : DH.TitsSystem)
    (P : SplitPairing F E T J) (b : P.Base) (PH : SplitPairing F E T JH) (bH : PH.Base)
    (W : Type w) [Group W] [TopologicalSpace W] (q : W →ₜ* (E ≃ₐ[F] E))
    (art : Subgroup W → W → Eˣ) (L : TwistedMatrixLGroup W) (aL : W → ComplexGL L.n)
    (Dat : EndoscopicDatum L aL)
    (hconn : IsConnected ((fun g => (g, (1 : W))) ⁻¹' (Dat.group : Set (ComplexGL L.n × W))))
    (j : SplitDual F E T →* ComplexGL L.n) (x : J → Multiplicative ℂ →* ComplexGL L.n)
    (xH : JH → Multiplicative ℂ →* ComplexGL L.n) (s₀ sH : W → ComplexGL L.n)
    (pG : DG.Gauge) (fG : weilPullback (CG.cocycle pG) q →ₜ* L.group)
    (pH : DH.Gauge) (fH : weilPullback (CH.cocycle pH) q →ₜ* (Dat.toMatrixLGroup hconn).group),
    ChiComparisonLaw CG P b q art L.toMatrixLGroup j x s₀ pG fG →
    ChiComparisonLaw CH PH bH q art (Dat.toMatrixLGroup hconn) j xH sH pH fH →
    ∀ χ : splitCharacters F E T → Eˣ → ℂˣ,
      IsChiDatum (characterLattice.galoisRepresentation F E T) (rootFinset E iG) χ ∧
        IsContinuousChiDatum (characterLattice.galoisRepresentation F E T) (rootFinset E iG) χ →
      IsChiDatum (characterLattice.galoisRepresentation F E T) (rootFinset E iH) χ ∧
        IsContinuousChiDatum (characterLattice.galoisRepresentation F E T) (rootFinset E iH) χ →
    ∀ a : W → SplitDual F E T,
      IsDeltaIIITwoCocycle Dat P b PH bH (characterLattice.galoisRepresentation F E T)
        (torusAction F E T) q.toMonoidHom (weilChi q art χ) j x xH s₀ sH a →
    ∃ (cG cH : W → ComplexGL L.n) (θG : GenuineCharacter DG.inl) (θH : GenuineCharacter DH.inl)
      (AG : DG.WeilChoice q) (AH : DH.WeilChoice q) (ξG : TorusLHom q L.toMatrixLGroup T)
      (ξH : TorusLHom q (Dat.toMatrixLGroup hconn) T),
      IsChiTwist CG q art L.toMatrixLGroup pG fG χ θG AG ξG ∧
        HasWeilMatrix q L.toMatrixLGroup j ξG cG ∧
      IsChiTwist CH q art (Dat.toMatrixLGroup hconn) pH fH χ θH AH ξH ∧
        HasWeilMatrix q (Dat.toMatrixLGroup hconn) j ξH cH ∧
      ∀ w, cH w = j (a w) * cG w

end Langlands.Endoscopy.Cover
