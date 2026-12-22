import Langlands.Endoscopy.TransferFactor.RelativeSteps
import Langlands.Endoscopy.TransferFactor.DeltaIIITwoUniqueness
import Langlands.Endoscopy.TransferFactor.DeltaIIITwoCocycleClass

/-! # Changing `s_T`, the Borel subgroups and the Γ-splittings in `Δ_0` (statements)

Langlands–Shelstad, *On the definition of transfer factors* (1987), Theorem 3.7.A, the step
where admissible choices `c` for `(γ_H, γ_G)` (quasi-split `G`) are changed only in `s_T`, the root
data with their bases, the embedding `T̂ → Ĝ` and the simple root homomorphisms of the
Γ-splittings of `ᴸG` and `𝓗`. This module states:

* `DeltaIIITwoEmbeddingTransportStatement`: Langlands–Shelstad (2.6.1) and Lemma 2.6.A for
  admissible choices. Every χ-data embedding `ξ_T` for `c` is carried, by an element `k` of `Ĝ`
  that carries the old `T̂ → Ĝ` to the new one, to a χ-data embedding for the new Γ-splitting
  of `ᴸG`, and likewise `ξ_{T_H}` by an element `kH` of `Ĥ` for the new Γ-splitting of `𝓗`.
* `DeltaZeroSplittingChangeReductionStatement`: the uniqueness of the value of `Δ_III₂` at
  admissible choices (`DeltaIIITwoChoiceValueEqStatement`), the cocycle class statement for `a`
  (`DeltaIIITwoChoiceCocycleClassStatement`) and the transport statement together imply
  `DeltaZeroSplittingChangeStatement`, the splitting step of the proof of Theorem 3.7.A.
-/

noncomputable section

set_option backward.isDefEq.respectTransparency false

open CategoryTheory AlgebraicGeometry Langlands.GroupScheme
open Langlands.Endoscopy.LocalDuality Langlands.Endoscopy.Data Langlands.Endoscopy.Parameter
open scoped CategoryTheory.MonObj

namespace Langlands.Endoscopy.TransferFactor

universe u

/-- Langlands–Shelstad (2.6.1), (2.6.2) (Lemma 2.6.A) for admissible choices, quasi-split `G`:
when admissible choices `c` for `(γ_H, γ_G)` are changed only in `s_T`, the root data with their
bases, the embedding `T̂ → Ĝ` and the simple root homomorphisms of the Γ-splittings, every χ-data
embedding `ξ_T` for `c` (matrix part `cG`) is carried, by conjugation by an element `k` of `Ĝ`
(which may depend on `ξ_T`) that carries `T̂ → Ĝ` of `c` to the new one, onto a χ-data embedding
for the new Γ-splitting of `ᴸG`, and likewise every `ξ_{T_H}` (matrix part `cH`) by an element
`kH` of `Ĥ` for the new Γ-splitting of `𝓗`. -/
def DeltaIIITwoEmbeddingTransportStatement : Prop :=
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
      IsQuasiSplitChoice D q a₀ dsc dG dH ℓ pair art jH s₀ sH γH γG c →
      IsQuasiSplitChoice D q a₀ dsc dG dH ℓ pair art jH s₀ sH γH γG
        { c with
          sT := sT, rootDatum := rootDatum, base := base, rootDatumH := rootDatumH,
          baseH := baseH, dualTorus := dualTorus, rootHom := rootHom, rootHomH := rootHomH } →
      (∀ cG : W → ComplexGL L.n,
        IsChiEmbedding L.group c.rootDatum c.base
          (characterLattice.galoisRepresentation F K c.torus)
          (cocharacterLattice.galoisRepresentation F K c.torus) q c.weilChi c.dualTorus
          c.rootHom s₀ cG →
        ∃ (k : ComplexGL L.n) (cG' : W → ComplexGL L.n),
          ((k, 1) : ComplexGL L.n × W) ∈ L.group ∧
          (∀ t, dualTorus t = k * c.dualTorus t * k⁻¹) ∧
          IsChiEmbedding L.group rootDatum base
            (characterLattice.galoisRepresentation F K c.torus)
            (cocharacterLattice.galoisRepresentation F K c.torus) q c.weilChi dualTorus
            rootHom s₀ cG' ∧
          ∀ w, cG' w = k * cG w * k⁻¹) ∧
      ∀ cH : W → ComplexGL L.n,
        IsChiEmbedding D.group c.rootDatumH c.baseH
          (characterLattice.galoisRepresentation F K c.torus)
          (cocharacterLattice.galoisRepresentation F K c.torus) q c.weilChi c.dualTorus
          c.rootHomH sH cH →
        ∃ (kH : ComplexGL L.n) (cH' : W → ComplexGL L.n),
          ((kH, 1) : ComplexGL L.n × W) ∈ D.group ∧
          (∀ t, dualTorus t = kH * c.dualTorus t * kH⁻¹) ∧
          IsChiEmbedding D.group rootDatumH baseH
            (characterLattice.galoisRepresentation F K c.torus)
            (cocharacterLattice.galoisRepresentation F K c.torus) q c.weilChi dualTorus
            rootHomH sH cH' ∧
          ∀ w, cH' w = kH * cH w * kH⁻¹

/-- The uniqueness of the value of `Δ_III₂` at admissible choices
(`DeltaIIITwoChoiceValueEqStatement`), the cocycle class statement for the cocycle `a` of
Langlands–Shelstad §3.5 (`DeltaIIITwoChoiceCocycleClassStatement`) and the transport (2.6.1),
(2.6.2) of χ-data embeddings (`DeltaIIITwoEmbeddingTransportStatement`) imply the splitting step
`DeltaZeroSplittingChangeStatement` of Langlands–Shelstad's proof of Theorem 3.7.A. -/
def DeltaZeroSplittingChangeReductionStatement : Prop :=
  DeltaIIITwoChoiceValueEqStatement.{u} → DeltaIIITwoChoiceCocycleClassStatement.{u} →
    DeltaIIITwoEmbeddingTransportStatement.{u} → DeltaZeroSplittingChangeStatement.{u}

end Langlands.Endoscopy.TransferFactor
