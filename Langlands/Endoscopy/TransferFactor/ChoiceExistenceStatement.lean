import Langlands.Endoscopy.TransferFactor.WeilRelativeStatements
import Langlands.Endoscopy.TransferFactor.InnerForm
import Langlands.Endoscopy.Cover.ChiParameter

/-! # Auxiliary data on a prescribed admissible embedding

Existence at the image of the prescribed point and transport to rational points in its
geometric conjugacy class, in the setting of Langlands–Shelstad §§2–3.
-/

noncomputable section

open CategoryTheory AlgebraicGeometry Langlands.GroupScheme
open Langlands.Endoscopy.LocalDuality Langlands.Endoscopy.Data Langlands.Endoscopy.Parameter
open scoped CategoryTheory.MonObj

namespace Langlands.Endoscopy.TransferFactor.Weil

universe u

/-- Reciprocity on the stabilizers of the roots of `(G,T)` for the same `art` as in the
transfer data. For a local field `F` the module topology induces the local field topology
on each finite root field. -/
def IsRootArtinFamily {F K : Type u} [Field F] [Field K] [Algebra F K] [TopologicalSpace F]
    [IsSepClosure F K] {W : Type u} [Group W] [TopologicalSpace W]
    (q : W →* (K ≃ₐ[F] K)) (art : Subgroup W → W → Kˣ)
    {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]
    {T : CommGroupScheme (Spec (CommRingCat.of F))} (iT : T.toGrp ⟶ G) : Prop :=
  letI : TopologicalSpace K := moduleTopology F K
  ∃ (hq : Continuous q) (hG : IsConnectedReductive G) (hi : IsMaximalTorus iT),
    (Cover.CoverDatum.ofRoots hG hi
      (AlgebraicFundamentalGroup.isSplitTorus_baseChange_of_isSepClosure
        (k := F) (E := K) T hi.1)).IsArtinFamily { q with continuous_toFun := hq } art

/-- Langlands–Shelstad §§2.2–2.6 and 3.1–3.5, existence at the initial image. Only the
auxiliary entries of the record are chosen. The two tori, their inclusions, `f` and `δH`
are the prescribed ones. -/
def QuasiSplitChoiceExistsStatement : Prop :=
  ∀ (F K : Type u) [Field F] [Field K] [Algebra F K] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F] [IsSepClosure F K] [IsGalois F K]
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
    D.s ∈ Set.range jH →
    ∀ (T : CommGroupScheme (Spec (CommRingCat.of F))) (iT : T.toGrp ⟶ G)
      (hT : IsMaximalTorus iT) (TH : CommGroupScheme (Spec (CommRingCat.of F)))
      (iH : TH.toGrp ⟶ H) (f : TH ⟶ T) (δH : affinePoints TH.toGrp (CommAlgCat.of F F)),
      IsRootArtinFamily q art iT →
      IsMaximalTorus iH → IsIso f → IsAdmissibleEmbedding dG dH ℓ iT iH f →
      IsStronglyRegularPoint F K (affinePointsTarget T.toGrp iT (CommAlgCat.of F F)
        (affinePointsTarget TH.toGrp (CommGroupScheme.groupHom f) (CommAlgCat.of F F) δH)) →
      ∃ (aData : splitCharacters F K T → Kˣ) (chi : splitCharacters F K T → Kˣ → ℂˣ)
        (weilChi : splitCharacters F K T → W → ℂˣ)
        (sT : Multiplicative (cocharacterLattice
          ((CommGroupScheme.baseChange (algebraBaseMap F K)).obj T)) →* ℂˣ)
        (rootDatum : RootPairing (rootFinset K iT) ℤ (splitCharacters F K T)
          (cocharacterLattice ((CommGroupScheme.baseChange (algebraBaseMap F K)).obj T)))
        (base : rootDatum.Base)
        (rootDatumH : RootPairing (rootFinsetFrom K iT iH f) ℤ (splitCharacters F K T)
          (cocharacterLattice ((CommGroupScheme.baseChange (algebraBaseMap F K)).obj T)))
        (baseH : rootDatumH.Base)
        (dualTorus : (Multiplicative (cocharacterLattice
          ((CommGroupScheme.baseChange (algebraBaseMap F K)).obj T)) →* ℂˣ) →* ComplexGL L.n)
        (rootHom : rootFinset K iT → Multiplicative ℂ →* ComplexGL L.n)
        (rootHomH : rootFinsetFrom K iT iH f → Multiplicative ℂ →* ComplexGL L.n),
        IsQuasiSplitChoice D q a₀ dsc dG dH ℓ pair art jH s₀ sH
          (affinePointsTarget TH.toGrp iH (CommAlgCat.of F F) δH)
          (affinePointsTarget T.toGrp iT (CommAlgCat.of F F)
            (affinePointsTarget TH.toGrp (CommGroupScheme.groupHom f) (CommAlgCat.of F F) δH))
          ⟨T, iT, hT, TH, iH, f, δH, aData, chi, weilChi, sT, rootDatum, base, rootDatumH, baseH,
            dualTorus, rootHom, rootHomH⟩

/-- Langlands–Shelstad §3.4. A choice at its strongly regular initial image works unchanged
at every rational point geometrically conjugate to that image. The witness for the value of
`Δ_III₁` is recomputed at the new point. -/
def QuasiSplitChoiceConjugateStatement : Prop :=
  ∀ (F K : Type u) [Field F] [Field K] [Algebra F K] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F] [IsSepClosure F K] [IsGalois F K]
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
    ∀ (γH : affinePoints H (CommAlgCat.of F F)) (c : QuasiSplitChoice F K L G H),
      IsStronglyRegularPoint F K c.imageInG →
      IsQuasiSplitChoice D q a₀ dsc dG dH ℓ pair art jH s₀ sH γH c.imageInG c →
      ∀ (γG : affinePoints G (CommAlgCat.of F F)) (x : affinePoints G (CommAlgCat.of F K)),
        x * GaloisPoint.extend F K G γG * x⁻¹ = GaloisPoint.extend F K G c.imageInG →
        IsQuasiSplitChoice D q a₀ dsc dG dH ℓ pair art jH s₀ sH γH γG c

end Langlands.Endoscopy.TransferFactor.Weil
