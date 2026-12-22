import Langlands.Endoscopy.Cover.ComparisonMatrices
import Langlands.Endoscopy.Cover.ComparisonRoots
import Langlands.Endoscopy.Cover.Descent
import Langlands.Endoscopy.Cover.WeilEvaluation
import Langlands.Endoscopy.TransferFactor.NormalizationStatements

/-! # The comparison at a single quasi-split Langlands–Shelstad choice -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

open CategoryTheory AlgebraicGeometry Langlands.GroupScheme
open Langlands.Endoscopy.Data Langlands.Endoscopy.Parameter
open Langlands.Endoscopy.TransferFactor Langlands.GroupTheory
open scoped Classical

namespace Langlands.Endoscopy.Cover

universe u v w t r

section
variable {B : Type u} {A : Type v} {E : Type w} {Z : Type t} {Y : Type r}
  [Group B] [Group A] [Group E] [Group Z] [Group Y]
  (C : GroupExtension A E B) (P : GroupExtension Z Y B)

/-- The product of the character for the given splitting and the auxiliary twist. -/
def comparisonTwist (μ : E →* ℂˣ) (ν : Y →* ℂˣ) : Pullback C.rightHom P.rightHom →* ℂˣ :=
  μ.comp (pullbackFst _ _) * ν.comp (pullbackSnd _ _)

/-- The anti-genuine function on the fibre through `e` with prescribed value `d`,
extended by zero to the other fibres. -/
def fibreFactor (χ : A →* ℂˣ) (e : E) (d : ℂ) (e' : E) : ℂ :=
  if C.rightHom e' = C.rightHom e then
    (((χ (Function.invFun C.inl (e' * e⁻¹)))⁻¹ : ℂˣ) : ℂ) * d else 0

end

/-- Evaluate the three parameters on a common lift. Here `a` is the LS
cocycle, `r` is the quotient of the two χ-cochains, `r₁` the correction
to the endoscopic section, and `k` the parameter of the canonical ratio. -/
def ChoiceEvaluation {W M B : Type u} [Group W] [TopologicalSpace W] [AddCommGroup M] [Group B]
    (γ : B) (a r r₁ k : W → DualPoints M) (vχ v₃ : ℂˣ) (d Δ R Δ₀ : ℂ) : Prop :=
  ∀ {Γ : Type u} [Group Γ] [TopologicalSpace Γ]
    (ρ : Representation ℤ Γ M) (q : W →ₜ* Γ)
    {S : Type u} [CommGroup S] [TopologicalSpace S]
    (L : ordinaryCocycles ρ q →* (S →ₜ* ℂˣ)) (hL : IsOrdinaryTorusLLC ρ q L),
    BoundedCochainLifting ρ q →
    ∀ (p : UniversalTorusCover ρ q L hL) (z : ordinaryCocycles ρ q),
    (∀ w, AnalyticDual.character ρ (z.val w) = a w) → L z p.val.1 = v₃ →
    ∀ (tr tx : TwoCocycle ρ) (η : ℂˣ),
    HasWeilValue p tr r vχ → HasWeilValue p tx r₁⁻¹ η →
    (∃! I, HasWeilValue p (tr / tx) k I) ∧
    ∀ I, HasWeilValue p (tr / tx) k I →
    let dx := d * (I : ℂ)
    vχ * v₃ = I * η ∧ Δ = dx * (η : ℂ) ∧ Δ₀ = dx * (η : ℂ) * R ∧
    ∀ (A : Type v) (E : Type w) (Z : Type t) (Y : Type r)
      [Group A] [Group E] [Group Z] [Group Y]
      (C : GroupExtension A E B) (P : GroupExtension Z Y B)
      (χ : A →* ℂˣ) (μ : ExtensionCharacter C χ) (ν : Y →* ℂˣ)
      (p₀ : Pullback C.rightHom P.rightHom),
      C.rightHom p₀.val.1 = γ → μ.val p₀.val.1 = η →
      let μ₁ := comparisonTwist C P μ.val ν
      let lam := (ν.comp P.inl)⁻¹
      let Δx := fibreFactor C χ p₀.val.1 dx
      IsComparingCharacter C P χ lam μ₁ ∧ Δx ∈ antiGenuineSpace C χ ∧
      ∀ y : Pullback C.rightHom P.rightHom, C.rightHom y.val.1 = γ →
        Δ * (ν y.val.2 : ℂ) = Δx y.val.1 * (μ₁ y : ℂ) ∧
        Δ₀ * (ν y.val.2 : ℂ) = Δx y.val.1 * (μ₁ y : ℂ) * R ∧
        ∀ b, Δ * (ν (P.inl b * y.val.2) : ℂ) =
          ((lam b)⁻¹ : ℂˣ) * (Δ * (ν y.val.2 : ℂ))

open scoped CategoryTheory.MonObj

/-- Choice-by-choice comparison for the LS matrix realization with a splitting of
`𝓗`. All three character parameters use the same torus coordinates. An auxiliary
character on the z-extension is allowed, with inverse central restriction `lam`. -/
def ChoiceComparisonStatement : Prop :=
  ComparisonRootsStatement.{u} → ComparisonMatricesStatement.{u,u,u,u,u,u} →
  WeilEvaluationStatement.{u,u,u} →
  ∀ (F K : Type u) [Field F] [Field K] [Algebra F K] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [IsSepClosure F K]
    (W : Type u) [Group W] [TopologicalSpace W] (L : TwistedMatrixLGroup W)
    (aL : W → ComplexGL L.n) (D D' : EndoscopicDatum L aL) (q : W →* (K ≃ₐ[F] K))
    (G H : GroupScheme (Spec (CommRingCat.of F))) [IsAffineHom G.X.hom] [IsAffineHom H.X.hom]
    [LocallyOfFiniteType G.X.hom] [LocallyOfFiniteType H.X.hom]
    (a₀ : AlgebraicFundamentalGroup.Choice F G) [IsAffineHom a₀.cover.X.hom]
    [LocallyOfFiniteType a₀.cover.X.hom] (dsc : GaloisPinningData F K a₀.cover)
    (dG : GaloisPinningData F K G) (dH : GaloisPinningData F K H)
    (ℓ : cocharacterLattice dH.toSplitPinning.torus →+ cocharacterLattice dG.toSplitPinning.torus)
    (pair : TorusPairingFamily F K W) (art : Subgroup W → W → Kˣ)
    (jH : PinnedDualTorus dH →* ComplexGL L.n) (s₀ sH : W → ComplexGL L.n)
    (vF : AbsoluteValue F ℝ) (γH : affinePoints H (CommAlgCat.of F F))
    (γG : affinePoints G (CommAlgCat.of F F)) (c : QuasiSplitChoice F K L G H),
    IsInverseDatum D D' → IsQuasiSplitChoice D' q a₀ dsc dG dH ℓ pair art jH s₀ sH γH γG c →
    IsConnectedReductive G → IsConnectedReductive H → IsMaximalTorus c.inclusionH →
    IsIso c.embedding →
    IsSplitTorus ((CommGroupScheme.baseChange (algebraBaseMap F K)).obj c.torus).toGrp →
    IsSplitTorus ((CommGroupScheme.baseChange (algebraBaseMap F K)).obj c.torusH).toGrp →
    let ρ := characterLattice.galoisRepresentation F K c.torus
    let τ := cocharacterLattice.galoisRepresentation F K c.torus
    let S := rootFinset K c.inclusion \ rootFinsetFrom K c.inclusion c.inclusionH c.embedding
    let γT := pointValues F K c.torus (pointImage c.embedding c.point)
    let j := c.dualTorus
    let d := choiceDeltaI a₀ dsc c * choiceDeltaIIIOne a₀ γG c
    let Δ := choiceDeltaI a₀ dsc c * choiceDeltaII c * choiceDeltaIIIOne a₀ γG c *
      choiceDeltaIIITwo D' q pair s₀ sH c
    (∀ α ∈ S, rootValue γT α ≠ 1) →
    j c.sT = D.s⁻¹ ∧
    (∃ x, IsRootTuple ρ S γT x ∧ ∀ α ∈ S, (x α : K) - (x (-α) : K) = c.aData α) ∧
    (∃ a cG cH,
      IsChiEmbedding L.group c.rootDatum c.base ρ τ q c.weilChi j c.rootHom s₀ cG ∧
      IsChiEmbedding D'.group c.rootDatumH c.baseH ρ τ q c.weilChi j c.rootHomH sH cH ∧
      (∀ w, cH w = j (a w) * cG w) ∧
      choiceDeltaIIITwo D' q pair s₀ sH c = (pair c.torus a (Abelianization.of c.image) : ℂ)) ∧
    ∀ a cG cH,
      IsChiEmbedding L.group c.rootDatum c.base ρ τ q c.weilChi j c.rootHom s₀ cG →
      IsChiEmbedding D'.group c.rootDatumH c.baseH ρ τ q c.weilChi j c.rootHomH sH cH →
      (∀ w, cH w = j (a w) * cG w) →
      let v₃ := pair c.torus a (Abelianization.of c.image)
      let Δa := choiceDeltaI a₀ dsc c * choiceDeltaII c * choiceDeltaIIIOne a₀ γG c * (v₃ : ℂ)
      let Gcoord := ChiCoordinates L.group c.rootDatum c.base ρ τ q c.weilChi j c.rootHom s₀ cG
      let Hcoord := ChiCoordinates D'.group c.rootDatumH c.baseH ρ τ q c.weilChi j c.rootHomH sH cH
      (∃ rG mG, Gcoord rG mG) ∧ (∃ rH mH, Hcoord rH mH) ∧
      ∀ rG mG rH mH, Gcoord rG mG → Hcoord rH mH →
      ∀ x, IsRootTuple ρ S γT x →
      (∀ α ∈ S, IsSymmetric ρ α → (x α : K) - (x (-α) : K) = c.aData α) →
      ∀ (r₁ : W → DualPoints (cocharacterLattice ((CommGroupScheme.baseChange
        (algebraBaseMap F K)).obj c.torus))) (sX : W → ComplexGL L.n), (∀ w, j (r₁ w) * sH w = sX w) → (∀ w, mH w * j (r₁ w) = j (r₁ w) * mH w) →
      let k := sectionParameter j (fun w => mH w * sX w) (fun w => mG w * s₀ w)
      k = rG / rH * a * r₁ ∧
      let eval := ChoiceEvaluation.{u,v,w,t,r} γH a (rG / rH) r₁ k (tupleChi ρ S c.chi x) v₃ d
      eval Δa (choiceDeltaIV vF c) (Δa * choiceDeltaIV vF c) ∧
      (choiceDeltaIIITwo D' q pair s₀ sH c = (v₃ : ℂ) →
        eval Δ (choiceDeltaIV vF c) (deltaZero D' q a₀ dsc pair s₀ sH vF γG c))

end Langlands.Endoscopy.Cover
