import Langlands.Endoscopy.TransferFactor.WeilSplittingChange
import Langlands.Endoscopy.Cover.CanonicalEmbeddingPinningChange
import Langlands.Endoscopy.TransferFactor.DualTitsTwist

/-! # Transports of pinnings between the Γ-splittings of admissible choices (statements)

Langlands–Shelstad, *On the definition of transfer factors*, Math. Ann. 278 (1987), (2.6.1),
(2.6.2), in the matrix model, for the fixed data of `Weil.IsQuasiSplitTransferData`:

* `Weil.SplittingChangeTransportStatement`: when admissible choices `c` are changed only in `s_T`,
  the bases, the embedding `T̂ → Ĝ` and the simple root homomorphisms, the old and the new pinning
  carry twist data (`DualTits.TwistData`) for the same section and the same lift `δ` of the Galois
  action, and an element `g` of the dual group that commutes with the section carries the old
  pinning to the new one together with a Weyl element `ω`
  (`Cover.CanonicalEmbedding.IsPinningTransport`), for `ᴸG` and for `𝓗`;
* `Weil.SplittingChangeConjugatorOfTransportStatement`: these transports give the conjugators of
  `Weil.SplittingChangeConjugatorStatement`.

The file states and proves nothing else.
-/

noncomputable section

set_option backward.isDefEq.respectTransparency false

open CategoryTheory AlgebraicGeometry Langlands.GroupScheme
open Langlands.Endoscopy.LocalDuality Langlands.Endoscopy.Data Langlands.Endoscopy.Parameter
open scoped CategoryTheory.MonObj

namespace Langlands.Endoscopy.TransferFactor.Weil

universe u

/-- Langlands–Shelstad (2.6.1), (2.6.2) for admissible choices, quasi-split `G` and strongly
regular `γ_G`, for the fixed data of `Weil.IsQuasiSplitTransferData`. Let admissible choices `c`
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

end Langlands.Endoscopy.TransferFactor.Weil
