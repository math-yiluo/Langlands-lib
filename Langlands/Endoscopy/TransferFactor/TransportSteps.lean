import Langlands.Endoscopy.TransferFactor.RelativeSteps
import Langlands.Endoscopy.TransferFactor.InvariantUniqueness

/-! # Steps of the transport step of Langlands–Shelstad Theorem 3.7.A

`DeltaZeroTransportStatement` (module `Langlands.Endoscopy.TransferFactor.RelativeSteps`) passes
from one admissible choice `c` for `(γ_H, γ_G)` to the embedding data of another one `c'`. This
file states three steps of it:

* `EndoscopicCentralizerLeTorusStatement`: for strongly regular `γ_G` and an admissible choice,
  the centralizer of `γ_H` in `H(K)` lies in `T_H(K)`;
* `DeltaZeroTorusTransportStatement`: the conjugation `Int(h' h⁻¹)` carrying `T` to `T'` comes
  from isomorphisms `T ≅ T'`, `T_sc ≅ T'_sc` and `T_H ≅ T'_H` over `F` compatible with the
  embedding data (`IsChoiceTransport`);
* `DeltaZeroAlongTransportStatement`: along such isomorphisms there are remaining choices for the
  embedding data of `c'` that are admissible, give the same `Δ_II` and `Δ_IV` as `c`, and carry
  the values of `Δ_I Δ_III₁` and of `Δ_III₂` for `c` to values for the new choices.

The values of `Δ_I`, `Δ_III₁` and `Δ_III₂` are compared through the predicates
`IsDeltaIValue`, `IsDeltaIIIOneValue` and `IsDeltaIIITwoValue`, not through the functions
`deltaI`, `deltaIIIOne` and `deltaIIITwo`, which pick one value each.
-/

noncomputable section

set_option backward.isDefEq.respectTransparency false

open CategoryTheory AlgebraicGeometry Langlands.GroupScheme
open Langlands.Endoscopy.LocalDuality Langlands.Endoscopy.Data Langlands.Endoscopy.Parameter
open scoped CategoryTheory.MonObj

namespace Langlands.Endoscopy.TransferFactor

universe u

/-- The centralizer in `G(K)` of `p ∈ G(F)` lies in the image of `T(K)` under `i : T → G`. -/
def CentralizerLeImage (F K : Type u) [Field F] [Field K] [Algebra F K]
    {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]
    {T : CommGroupScheme (Spec (CommRingCat.of F))} (i : T.toGrp ⟶ G)
    (p : affinePoints G (CommAlgCat.of F F)) : Prop :=
  ∀ g : affinePoints G (CommAlgCat.of F K),
    g * GaloisPoint.extend F K G p = GaloisPoint.extend F K G p * g →
      g ∈ (affinePointsTarget T.toGrp i (CommAlgCat.of F K)).range

section Transport

variable {F K : Type u} [Field F] [Field K] [Algebra F K]
  {W : Type u} [Group W] {L : TwistedMatrixLGroup W}
  {G H : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom] [IsAffineHom H.X.hom]

/-- The isomorphisms `φ : T ≅ T'`, `φ_sc : T_sc ≅ T'_sc` and `ψ : T_H ≅ T'_H` over `F` carry the
embedding data of the choices `c` to those of `c'`, and over `K` the first two are the
conjugation by `x = h' h⁻¹ ∈ G_sc(K)`, where `h` and `h'` conjugate `γ_G` to the images
`γ_T = f(δ_H)` and `γ_{T'} = f'(δ'_H)` (as in `IsInvariantCocycle`). Here `T_sc` and `T'_sc`
are the preimages of `T` and `T'` in the simply connected cover `G_sc` of the choice `a₀`. -/
structure IsChoiceTransport (a₀ : AlgebraicFundamentalGroup.Choice F G)
    (γG : affinePoints G (CommAlgCat.of F F)) (c c' : QuasiSplitChoice F K L G H)
    (h h' : affinePoints a₀.cover (CommAlgCat.of F K)) (φ : c.torus ≅ c'.torus)
    (φsc : (choiceWithTorus a₀ c.inclusion c.isMaximal).scTorus ≅
      (choiceWithTorus a₀ c'.inclusion c'.isMaximal).scTorus)
    (ψ : c.torusH ≅ c'.torusH) : Prop where
  /-- `h γ_G h⁻¹ = γ_T`. -/
  conj : coverPoints F K a₀ h * GaloisPoint.extend F K G γG * (coverPoints F K a₀ h)⁻¹ =
    torusPoints F K (choiceWithTorus a₀ c.inclusion c.isMaximal)
      (GaloisPoint.extend F K c.torus.toGrp c.image)
  /-- `h' γ_G h'⁻¹ = γ_{T'}`. -/
  conj' : coverPoints F K a₀ h' * GaloisPoint.extend F K G γG * (coverPoints F K a₀ h')⁻¹ =
    torusPoints F K (choiceWithTorus a₀ c'.inclusion c'.isMaximal)
      (GaloisPoint.extend F K c'.torus.toGrp c'.image)
  /-- On `K`-points, `φ` is the conjugation by the image of `h' h⁻¹` in `G(K)`. -/
  torus : ∀ t : affinePoints c.torus.toGrp (CommAlgCat.of F K),
    torusPoints F K (choiceWithTorus a₀ c'.inclusion c'.isMaximal)
        (affinePointsTarget c.torus.toGrp (CommGroupScheme.groupHom φ.hom) (CommAlgCat.of F K) t) =
      coverPoints F K a₀ (h' * h⁻¹) *
        torusPoints F K (choiceWithTorus a₀ c.inclusion c.isMaximal) t *
        (coverPoints F K a₀ (h' * h⁻¹))⁻¹
  /-- On `K`-points, `φ_sc` is the conjugation by `h' h⁻¹` in `G_sc(K)`. -/
  scTorus : ∀ t : affinePoints (choiceWithTorus a₀ c.inclusion c.isMaximal).scTorus.toGrp
      (CommAlgCat.of F K),
    scTorusPoints F K (choiceWithTorus a₀ c'.inclusion c'.isMaximal)
        (affinePointsTarget _ (CommGroupScheme.groupHom φsc.hom) (CommAlgCat.of F K) t) =
      (h' * h⁻¹) * scTorusPoints F K (choiceWithTorus a₀ c.inclusion c.isMaximal) t *
        (h' * h⁻¹)⁻¹
  /-- `φ ∘ f = f' ∘ ψ` for the admissible embeddings `f : T_H → T` and `f' : T'_H → T'`. -/
  embedding : c.embedding ≫ φ.hom = ψ.hom ≫ c'.embedding
  /-- `i'_H ∘ ψ = i_H`. -/
  inclusionH : CommGroupScheme.groupHom ψ.hom ≫ c'.inclusionH = c.inclusionH
  /-- `ψ(δ_H) = δ'_H`. -/
  point : affinePointsTarget c.torusH.toGrp (CommGroupScheme.groupHom ψ.hom) (CommAlgCat.of F F)
    c.point = c'.point

end Transport

/-- For quasi-split `G`, data satisfying `IsQuasiSplitTransferData`, a strongly regular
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
    IsQuasiSplitTransferData D q a₀ dsc dG dH ℓ pair art jH s₀ sH →
    ∀ (γH : affinePoints H (CommAlgCat.of F F)) (γG : affinePoints G (CommAlgCat.of F F))
      (c : QuasiSplitChoice F K L G H),
      IsStronglyRegularPoint F K γG →
      IsQuasiSplitChoice D q a₀ dsc dG dH ℓ pair art jH s₀ sH γH γG c →
      CentralizerLeImage F K c.inclusionH γH

/-- For quasi-split `G`, data satisfying `IsQuasiSplitTransferData`, a strongly regular `γ_G` and
admissible choices `c`, `c'` for `(γ_H, γ_G)` whose tori `T`, `T'` contain the centralizers of
`γ_T`, `γ_{T'}` in `G(K)` and whose tori `T_H`, `T'_H` contain the centralizer of `γ_H` in
`H(K)`: for all `h, h' ∈ G_sc(K)` with `h γ_G h⁻¹ = γ_T` and `h' γ_G h'⁻¹ = γ_{T'}` there are
isomorphisms `T ≅ T'`, `T_sc ≅ T'_sc` and `T_H ≅ T'_H` over `F` satisfying
`IsChoiceTransport` (LS, proof of Theorem 3.7.A: the two admissible embeddings differ by
`Int(x)`, `x ∈ G_sc(K)`, restricting to an `F`-isomorphism `T → T'`). -/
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
    IsQuasiSplitTransferData D q a₀ dsc dG dH ℓ pair art jH s₀ sH →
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

/-- For quasi-split `G`, data satisfying `IsQuasiSplitTransferData`, a strongly regular `γ_G` and
admissible choices `c`, `c'` for `(γ_H, γ_G)` satisfying the centralizer conditions of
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
    IsQuasiSplitTransferData D q a₀ dsc dG dH ℓ pair art jH s₀ sH →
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

end Langlands.Endoscopy.TransferFactor
