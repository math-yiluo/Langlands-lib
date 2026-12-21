import Langlands.Endoscopy.TransferFactor.Relative

/-! # Relative factors with pair-dependent sections

Each `VaryingSections.QuasiSplitChoice` includes the two sections used for `Δ_III₂`.
The sections in the numerator and denominator need not agree. The compatibility
conditions use `dualTorus sT = D.s` without prescribing the dual torus map via a
fixed identification of the dual torus of the pinning of `H`. For fixed sections
and that identification, see `Langlands.Endoscopy.TransferFactor.Relative`.
-/

noncomputable section

set_option backward.isDefEq.respectTransparency false

open CategoryTheory AlgebraicGeometry Langlands.GroupScheme
open Langlands.Endoscopy.LocalDuality Langlands.Endoscopy.Data Langlands.Endoscopy.Parameter
open scoped CategoryTheory.MonObj

namespace Langlands.Endoscopy.TransferFactor.VaryingSections

universe u

attribute [local instance] relativeBaseChangeAffine

section Choice

variable (F K : Type u) [Field F] [Field K] [Algebra F K] {W : Type u} [Group W]
  (L : TwistedMatrixLGroup W) (G H : GroupScheme (Spec (CommRingCat.of F)))
  [IsAffineHom G.X.hom] [IsAffineHom H.X.hom]

/-- The auxiliary choices for one pair `(γ_H, γ_G)`, including both sections. -/
structure QuasiSplitChoice where
  /-- The maximal torus `T` of `G`. -/
  torus : CommGroupScheme (Spec (CommRingCat.of F))
  inclusion : torus.toGrp ⟶ G
  isMaximal : IsMaximalTorus inclusion
  /-- The maximal torus `T_H` of `H`. -/
  torusH : CommGroupScheme (Spec (CommRingCat.of F))
  inclusionH : torusH.toGrp ⟶ H
  /-- The admissible embedding `T_H → T`. -/
  embedding : torusH ⟶ torus
  /-- The point `δ_H ∈ T_H(F)` with `i_H(δ_H) = γ_H`. -/
  point : affinePoints torusH.toGrp (CommAlgCat.of F F)
  /-- `a`-data. -/
  aData : splitCharacters F K torus → Kˣ
  /-- χ-data, as characters of `F_α^×`. -/
  chi : splitCharacters F K torus → Kˣ → ℂˣ
  /-- The same χ-data, as characters of `W_{+α}`. -/
  weilChi : splitCharacters F K torus → W → ℂˣ
  /-- `s_T ∈ T̂ = Hom(X_*(T_K), ℂ^×)`. -/
  sT : Multiplicative (cocharacterLattice ((CommGroupScheme.baseChange (algebraBaseMap F K)).obj
    torus)) →* ℂˣ
  /-- The root datum of `(G_K, T_K)`, indexed by the roots. -/
  rootDatum : RootPairing (rootFinset K inclusion) ℤ (splitCharacters F K torus)
    (cocharacterLattice ((CommGroupScheme.baseChange (algebraBaseMap F K)).obj torus))
  /-- The base of a Borel subgroup `B ⊇ T` over `K`. -/
  base : rootDatum.Base
  /-- The roots of `T_H` in `H`, transported to `T` by the embedding. -/
  rootDatumH : RootPairing (rootFinsetFrom K inclusion inclusionH embedding) ℤ
    (splitCharacters F K torus)
    (cocharacterLattice ((CommGroupScheme.baseChange (algebraBaseMap F K)).obj torus))
  /-- The base of a Borel subgroup `B_H ⊇ T_H` over `K`. -/
  baseH : rootDatumH.Base
  /-- The embedding of `T̂` as the torus of Γ-splittings of `ᴸG` and of `𝓗`. -/
  dualTorus : (Multiplicative (cocharacterLattice
    ((CommGroupScheme.baseChange (algebraBaseMap F K)).obj torus)) →* ℂˣ) →* ComplexGL L.n
  /-- Simple root homomorphisms of the splitting of `Ĝ`. -/
  rootHom : rootFinset K inclusion → Multiplicative ℂ →* ComplexGL L.n
  /-- Simple root homomorphisms of the splitting of `Ĥ`. -/
  rootHomH : rootFinsetFrom K inclusion inclusionH embedding → Multiplicative ℂ →* ComplexGL L.n
  /-- The section of `ᴸG` for this pair. -/
  section₀ : W → ComplexGL L.n
  /-- The section of `𝓗` making it the L-group `ᴸH`. -/
  sectionH : W → ComplexGL L.n

end Choice

section Factor

variable {F K : Type u} [Field F] [Field K] [Algebra F K] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [IsSepClosure F K]
  {W : Type u} [Group W] [TopologicalSpace W] {L : TwistedMatrixLGroup W}
  {aL : W → ComplexGL L.n} (D : EndoscopicDatum L aL) (q : W →* (K ≃ₐ[F] K))
  {G H : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom] [IsAffineHom H.X.hom]
  [LocallyOfFiniteType G.X.hom] [LocallyOfFiniteType H.X.hom]
  (a₀ : AlgebraicFundamentalGroup.Choice F G) [IsAffineHom a₀.cover.X.hom]
  [LocallyOfFiniteType a₀.cover.X.hom] (dsc : GaloisPinningData F K a₀.cover)
  (dG : GaloisPinningData F K G) (dH : GaloisPinningData F K H)
  (ℓ : cocharacterLattice dH.toSplitPinning.torus →+ cocharacterLattice dG.toSplitPinning.torus)
  (pair : TorusPairingFamily F K W) (art : Subgroup W → W → Kˣ)

/-- The image `γ = f(δ_H) ∈ T(F)` of the point `δ_H` under the embedding `f : T_H → T`. -/
def QuasiSplitChoice.image (c : QuasiSplitChoice F K L G H) :
    affinePoints c.torus.toGrp (CommAlgCat.of F F) :=
  affinePointsTarget c.torusH.toGrp (CommGroupScheme.groupHom c.embedding) (CommAlgCat.of F F)
    c.point

/-- Compatibility of `c` with the pair `γ_H ∈ H(F)`, `γ_G ∈ G(F)` in the
formulation with sections chosen separately for each pair. -/
structure IsQuasiSplitChoice (γH : affinePoints H (CommAlgCat.of F F))
    (γG : affinePoints G (CommAlgCat.of F F)) (c : QuasiSplitChoice F K L G H) : Prop where
  rational : IsRationalSplitting dG ∧ IsRationalSplitting dH
  admissible : IsAdmissibleEmbedding dG dH ℓ c.inclusion c.inclusionH c.embedding
  point : affinePointsTarget c.torusH.toGrp c.inclusionH (CommAlgCat.of F F) c.point = γH
  aDatum : IsADatum (characterLattice.galoisRepresentation F K c.torus) (rootFinset K c.inclusion)
    c.aData
  chiDatum : IsChiDatum (characterLattice.galoisRepresentation F K c.torus)
    (rootFinset K c.inclusion) c.chi
  chi_weilChi : ∀ α ∈ rootFinset K c.inclusion,
    ∀ w ∈ plusStabilizer q (characterLattice.galoisRepresentation F K c.torus) α,
      c.weilChi α w = c.chi α
        (art (plusStabilizer q (characterLattice.galoisRepresentation F K c.torus) α) w)
  rootDatum : IsRootDatumOf (T := (CommGroupScheme.baseChange (algebraBaseMap F K)).obj c.torus)
    ((GroupScheme.baseChange (algebraBaseMap F K)).map c.inclusion) c.rootDatum
  rootSubpairing : IsRootSubpairing c.rootDatum c.rootDatumH
  rootsH : Set.range c.rootDatumH.root = ↑(rootFinsetFrom K c.inclusion c.inclusionH c.embedding)
  sT : c.dualTorus c.sT = D.s
  deltaI : ∃ v, IsDeltaIValue F K (choiceWithTorus a₀ c.inclusion c.isMaximal) dsc c.aData c.sT v
  deltaIIIOne : ∃ v, IsDeltaIIIOneValue F K (choiceWithTorus a₀ c.inclusion c.isMaximal) γG
    c.image c.sT v
  deltaIIITwo : ∃ v, IsDeltaIIITwoValue D c.rootDatum c.base c.rootDatumH c.baseH
    (characterLattice.galoisRepresentation F K c.torus)
    (cocharacterLattice.galoisRepresentation F K c.torus) q (pair c.torus)
    (Abelianization.of c.image) c.weilChi c.dualTorus c.rootHom c.rootHomH c.section₀ c.sectionH v

variable (v : AbsoluteValue F ℝ)

/-- `Δ_0(γ_H, γ_G) = Δ_I Δ_II Δ_III₁ Δ_III₂ Δ_IV` (Langlands–Shelstad (3.7), quasi-split `G`) for
the choices `c`. -/
def deltaZero (γG : affinePoints G (CommAlgCat.of F F)) (c : QuasiSplitChoice F K L G H) : ℂ :=
  (deltaI F K (choiceWithTorus a₀ c.inclusion c.isMaximal) dsc c.aData c.sT : ℂ) *
    deltaIIOf K c.inclusion c.inclusionH c.embedding c.aData c.chi c.point *
    (deltaIIIOne F K (choiceWithTorus a₀ c.inclusion c.isMaximal) γG c.image c.sT : ℂ) *
    (deltaIIITwo D c.rootDatum c.base c.rootDatumH c.baseH
      (characterLattice.galoisRepresentation F K c.torus)
      (cocharacterLattice.galoisRepresentation F K c.torus) q (pair c.torus)
      (Abelianization.of c.image) c.weilChi c.dualTorus c.rootHom c.rootHomH c.section₀
      c.sectionH : ℂ) *
    (deltaIVOf K v c.inclusion c.inclusionH c.embedding c.point : ℂ)

/-- `r` is the quotient `Δ(γ_H, γ_G; γ̄_H, γ̄_G) = Δ_0(γ_H, γ_G) / Δ_0(γ̄_H, γ̄_G)`
for some compatible choices for the two pairs, each with its own sections. -/
def IsRelativeFactorValue (γH : affinePoints H (CommAlgCat.of F F))
    (γG : affinePoints G (CommAlgCat.of F F)) (γH' : affinePoints H (CommAlgCat.of F F))
    (γG' : affinePoints G (CommAlgCat.of F F)) (r : ℂ) : Prop :=
  ∃ c c' : QuasiSplitChoice F K L G H,
    IsQuasiSplitChoice D q a₀ dsc dG dH ℓ pair art γH γG c ∧
      IsQuasiSplitChoice D q a₀ dsc dG dH ℓ pair art γH' γG' c' ∧
      r = deltaZero D q a₀ dsc pair v γG c / deltaZero D q a₀ dsc pair v γG' c'

/-- The normalization at `(γ̄_H, γ̄_G)` with pair-dependent sections: `Δ(γ_H, γ_G) = Δ(γ̄_H, γ̄_G) Δ_0(γ_H, γ_G) / Δ_0(γ̄_H, γ̄_G)` for all admissible choices. -/
def IsTransferFactorAt (Δ : affinePoints H (CommAlgCat.of F F) → affinePoints G (CommAlgCat.of F F) → ℂ)
    (γH' : affinePoints H (CommAlgCat.of F F)) (γG' : affinePoints G (CommAlgCat.of F F)) :
    Prop :=
  ∀ γH γG (c c' : QuasiSplitChoice F K L G H),
    IsQuasiSplitChoice D q a₀ dsc dG dH ℓ pair art γH γG c →
      IsQuasiSplitChoice D q a₀ dsc dG dH ℓ pair art γH' γG' c' →
      Δ γH γG = Δ γH' γG' *
        (deltaZero D q a₀ dsc pair v γG c / deltaZero D q a₀ dsc pair v γG' c')

end Factor

end Langlands.Endoscopy.TransferFactor.VaryingSections
