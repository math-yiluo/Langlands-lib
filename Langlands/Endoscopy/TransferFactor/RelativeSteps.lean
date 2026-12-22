import Langlands.Endoscopy.TransferFactor.RelativeStatements

/-! # The steps of the proof of Langlands–Shelstad Theorem 3.7.A (statements)

Langlands–Shelstad, *On the definition of transfer factors*, prove Theorem 3.7.A (the factor
`Δ_0(γ_H, γ_G) = Δ_I Δ_II Δ_III₁ Δ_III₂ Δ_IV` does not depend on the admissible choices) by
changing one choice at a time and comparing how the five terms change. This module states those
steps for the factor `deltaZero` of a quasi-split group, and the implication from the steps to
`DeltaZeroIndependenceStatement`:

* `DeltaZeroTransportStatement`: the passage from one admissible embedding `T_H → T` (with its
  point `δ_H`) to another, with the remaining choices transported (LS Lemmas 3.2.B, 3.3.B, 3.4.A,
  the remark in §3.5 and §3.6);
* `DeltaZeroSplittingChangeStatement`: for a fixed embedding, the change of `s_T`, of the root
  data with their bases (the Borel subgroups `B ⊇ T`, `B_H ⊇ T_H`) and of the Γ-splittings of
  `ᴸG` and `𝓗` used for `Δ_III₂` (LS §3.1, (2.6.1), (2.6.2));
* `DeltaZeroADataChangeStatement`: the change of `a`-data (LS Lemmas 3.2.C and 3.3.C, with 3.2.D);
* `DeltaZeroChiDataChangeStatement`: the change of χ-data (LS Lemmas 3.3.D and 3.5.A);
* `DeltaZeroIndependenceReductionStatement`: the four steps imply
  `DeltaZeroIndependenceStatement`.
-/

noncomputable section

set_option backward.isDefEq.respectTransparency false

open CategoryTheory AlgebraicGeometry Langlands.GroupScheme
open Langlands.Endoscopy.LocalDuality Langlands.Endoscopy.Data Langlands.Endoscopy.Parameter
open scoped CategoryTheory.MonObj

namespace Langlands.Endoscopy.TransferFactor

universe u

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
    IsQuasiSplitTransferData D q a₀ dsc dG dH ℓ pair art jH s₀ sH →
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
    IsQuasiSplitTransferData D q a₀ dsc dG dH ℓ pair art jH s₀ sH →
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
    IsQuasiSplitTransferData D q a₀ dsc dG dH ℓ pair art jH s₀ sH →
    ∀ (γH : affinePoints H (CommAlgCat.of F F)) (γG : affinePoints G (CommAlgCat.of F F))
      (c : QuasiSplitChoice F K L G H) (chi : splitCharacters F K c.torus → Kˣ → ℂˣ)
      (weilChi : splitCharacters F K c.torus → W → ℂˣ),
      IsStronglyRegularPoint F K γG →
      IsQuasiSplitChoice D q a₀ dsc dG dH ℓ pair art jH s₀ sH γH γG c →
      IsQuasiSplitChoice D q a₀ dsc dG dH ℓ pair art jH s₀ sH γH γG
        { c with chi := chi, weilChi := weilChi } →
      deltaZero D q a₀ dsc pair s₀ sH v γG c =
        deltaZero D q a₀ dsc pair s₀ sH v γG { c with chi := chi, weilChi := weilChi }

/-- The four steps of Langlands–Shelstad's proof of Theorem 3.7.A (transport to another admissible
embedding, and for a fixed embedding the changes of `s_T` with the Borel subgroups and
Γ-splittings, of `a`-data and of χ-data) imply Theorem 3.7.A for quasi-split `G`
(`DeltaZeroIndependenceStatement`). -/
def DeltaZeroIndependenceReductionStatement : Prop :=
  DeltaZeroTransportStatement.{u} → DeltaZeroSplittingChangeStatement.{u} →
    DeltaZeroADataChangeStatement.{u} → DeltaZeroChiDataChangeStatement.{u} →
      DeltaZeroIndependenceStatement.{u}

end Langlands.Endoscopy.TransferFactor
