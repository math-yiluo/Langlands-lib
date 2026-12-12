import Langlands.Covering.CentralCoverAutomorphicCuspidalVanishing
import Langlands.Covering.CentralCoverIntertwiningInvertedTube
import Langlands.Covering.CentralCoverStandardBruhatTestExpansion
import Langlands.Covering.CentralCoverIntertwiningRangeTransport
import Langlands.Global.AdelicIntertwiningInvertedRootReduction

noncomputable section

open AlgebraicGeometry CategoryTheory Set
open scoped CategoryTheory.MonObj

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false

namespace Langlands.Covering.CentralCover

open Langlands.GroupScheme Langlands.Global AdelicGroupPoints StandardParabolicFamily
open Langlands.Analysis.Meromorphic Langlands.Automorphic.GroupSchemeFunctions
open Langlands.Aubert.General.RationalPointFamily

universe u v

section Congruence

variable {F : Type u} [Field F] [NumberField F]
  {G H : GroupScheme (Spec (CommRingCat.of F))} [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
  [IsAffine H.X.left]
  {u₁ u₂ : H ⟶ G} [IsClosedImmersion u₁.hom.hom.left] [IsClosedImmersion u₂.hom.hom.left]
  {E : Type v} [Group E]

private theorem coverSubgroupConstantTerm_congr_hom (h : u₁ = u₂)
    (j₁ : AdelicSubgroupPoints.adelicPoints F G (SubgroupFunctor.range u₁) →* E)
    (j₂ : AdelicSubgroupPoints.adelicPoints F G (SubgroupFunctor.range u₂) →* E)
    (hj : ∀ a b, a.val = b.val → j₁ a = j₂ b) (φ : E → ℂ) :
    coverSubgroupConstantTerm u₁ j₁ φ = coverSubgroupConstantTerm u₂ j₂ φ := by
  subst u₂
  rw [show j₁ = j₂ from MonoidHom.ext fun x => hj x x rfl]

end Congruence

variable {F : Type u} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom] [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
  (fam : StandardParabolicFamily F G) [Fintype (relativeWeylGroup fam.i)]
  [∀ J, Mono (CommGroupScheme.groupHom (fam.f J)).hom.hom.left]
  {K : Subgroup (AdelicGroupPoints F G)} (hK : ∀ J, IsIwasawaCompact (fam.p J) K)
  (h₀ : IsIwasawaCompact (fam.p (fam.indexOfSimpleRoots ∅)) K)
  {E : Type v} [Group E] [TopologicalSpace E] [IsTopologicalGroup E]
  {π : E →* AdelicGroupPoints F G} {σ : rationalSubgroup F G →* E}
  (lifts : CoverStandardRadicalLifts fam π σ) (hπ : IsFiniteCentralCovering π) (hσ : IsRationalLift π σ)
  {N d : ℕ} (rho : MatrixRepresentation G (Fin N))
  (hsmooth : SmoothOfRelativeDimension d G.X.hom) (hcalc : AdelicDifferentialCommutator F G hsmooth)

attribute [local instance] StandardParabolicFamily.affineM StandardParabolicFamily.affineP
  StandardParabolicFamily.affineU StandardParabolicFamily.finiteTypeM
  StandardParabolicFamily.closedU StandardParabolicFamily.isClosedImmersion_p

variable {I I₁ J : StandardIndex F G fam.i fam.ν} {n : normalizerPoints fam.i}
  (pc : StandardBruhatPiece fam I J I₁ J n)
  (jS : AdelicSubgroupPoints.adelicPoints F G
    (SubgroupFunctor.range (fam.iU I₁ ≫ pc.source.inclusion ≫ fam.p I)) →* E)
  (jT : AdelicSubgroupPoints.adelicPoints F G
    (SubgroupFunctor.range (fam.iU J ≫ pc.target.inclusion ≫ fam.p J)) →* E)

local notation "rI" => fam.rootPresentation I
local notation "hA" => (fam.isCompatible I).splitComponent.isCentralSplitTorus.1.1
local notation "hT" => fam.maximalSplit.isSplitSubtorus.1
local notation "S" => pc.toConstantTermSummand h₀
local notation "Auto" L => IsCoverAutomorphicFunctionOn hsmooth hcalc π
  (parabolicCoverSubgroup σ (fam.iU L) (fam.l L) (lifts.representedRadicalLift L))
  (K.comap (ofInfinite F G).toMonoidHom) rho
local notation "op" => intertwiningOperator (hK I₁) (hK J) π σ (fam.iU I₁) (fam.l I₁) (fam.iU J)
  (lifts.representedRadicalLift J) pc.conjugation pc.target.projection n.val
local notation "inner" => intertwiningIntegral (S).iwasawa π σ (S).iU' ((S).iV' ≫ (S).g' ≫ fam.p J) jT (S).w
local notation "ct" => coverSubgroupConstantTerm ((S).iU' ≫ (S).f ≫ fam.p I) jS

omit [Fintype (relativeWeylGroup fam.i)]
  [∀ J, Mono (CommGroupScheme.groupHom (fam.f J)).hom.hom.left] [IsTopologicalGroup E] in
include hπ in
set_option maxHeartbeats 4500000 in
private theorem fullPieceIntegral_eq
    (hjS : IsUnipotentLift π σ _ jS) (hjT : IsUnipotentLift π σ _ jT)
    (φ : E → ℂ) (mu : ComplexCharacterParameter F (fam.P I₁)) :
    inner (ct φ) mu =
      intertwiningIntegral (hK I₁) π σ (fam.iU I₁) (fam.iU J ≫ fam.p J)
        (coverRepresentedRadicalLift (fam.iU J) (lifts.representedRadicalLift J))
        n.val (lifts.constantTerm I₁ φ) mu := by
  let uS := fam.iU I₁ ≫ pc.source.inclusion ≫ fam.p I
  let uT := fam.iU J ≫ pc.target.inclusion ≫ fam.p J
  let u₁ := fam.iU I₁ ≫ fam.p I₁
  let u₂ := fam.iU J ≫ fam.p J
  have hS : uS = u₁ := by simp only [uS, u₁, pc.source.inclusion_comp]
  have hTg : uT = u₂ := by simp only [uT, u₂, pc.target.inclusion_comp]
  let : LocallyOfFiniteType (fam.U I₁).X.hom := by let := (fam.isUnipotentRadical I₁).1.smooth; infer_instance
  let : LocallyOfFiniteType (fam.U J).X.hom := by let := (fam.isUnipotentRadical J).1.smooth; infer_instance
  have hleS : AdelicSubgroupPoints.adelicPoints F G (SubgroupFunctor.range uS) ≤
      parabolicUnipotentImage F (fam.p I₁) (fam.iU I₁) := by rw [hS]; exact le_rfl
  have hleT : AdelicSubgroupPoints.adelicPoints F G (SubgroupFunctor.range uT) ≤
      parabolicUnipotentImage F (fam.p J) (fam.iU J) := by rw [hTg]; exact le_rfl
  have hEqS := unipotentLift_eq_of_le hπ uS (fam.isUnipotentRadical I₁).1.isUnipotent
    hleS hjS.lift (lifts.isLift_representedRadicalLift I₁).lift
  have hEqT := unipotentLift_eq_of_le hπ uT (fam.isUnipotentRadical J).1.isUnipotent
    hleT hjT.lift (lifts.isLift_representedRadicalLift J).lift
  have hcompatS (x : AdelicSubgroupPoints.adelicPoints F G (SubgroupFunctor.range uS))
      (y : AdelicSubgroupPoints.adelicPoints F G (SubgroupFunctor.range u₁)) (h : x.val = y.val) :
      jS x = lifts.representedRadicalLift I₁ y := by
    rw [hEqS]
    exact congrArg (lifts.representedRadicalLift I₁) (Subtype.ext h)
  have hcompatT (x : AdelicSubgroupPoints.adelicPoints F G (SubgroupFunctor.range uT))
      (y : AdelicSubgroupPoints.adelicPoints F G (SubgroupFunctor.range u₂)) (h : x.val = y.val) :
      jT x = coverRepresentedRadicalLift (fam.iU J) (lifts.representedRadicalLift J) y := by
    rw [hEqT]
    exact congrArg (lifts.representedRadicalLift J) (Subtype.ext h)
  let : IsClosedImmersion uS.hom.hom.left := (S).closedU
  let : IsClosedImmersion uT.hom.hom.left := (S).closedV
  have hCT : ct φ = lifts.constantTerm I₁ φ := by
    rw [← lifts.coverSubgroupConstantTerm_representedRadicalLift]
    exact coverSubgroupConstantTerm_congr_hom hS jS (lifts.representedRadicalLift I₁) hcompatS φ
  rw [hCT]
  refine coverIntertwiningIntegralRangeTransport (S).iwasawa (hK I₁) π σ (fam.iU I₁) (fam.iU I₁)
    uT u₂ jT (coverRepresentedRadicalLift (fam.iU J) (lifts.representedRadicalLift J)) n.val
    (congrArg SubgroupFunctor.range hS) (congrArg SubgroupFunctor.range hTg) hcompatT
    (lifts.constantTerm I₁ φ) mu mu ?_
  let : IsClosedImmersion (pc.source.inclusion ≫ fam.p I).hom.hom.left := (S).closedP
  have he : 𝟙 (fam.P I₁) ≫ (pc.source.inclusion ≫ fam.p I) = fam.p I₁ :=
    (Category.id_comp _).trans pc.source.inclusion_comp
  have h := coverParameterTwist_restrict_of_comp_eq (S).iwasawa (hK I₁) π (𝟙 (fam.P I₁))
    he (lifts.constantTerm I₁ φ) mu
  have hId : parameterRestrict (𝟙 (fam.P I₁)) mu = mu :=
    LinearMap.congr_fun (Langlands.Global.parameterRestrict_id (F := F) (H := fam.P I₁)) mu
  exact h.trans (congrArg (parameterTwist (hK I₁) π (lifts.constantTerm I₁ φ)) hId)

set_option maxHeartbeats 4500000 in
/-- In the regular source region the full-target Bruhat integral is a
twisted finite expansion on the target, with meromorphic coefficients
having poles along the original source's unipotent root hyperplanes. -/
def CoverFullBruhatRootExpansionStatement : Prop :=
  have := ‹IsTopologicalGroup E›
  have := hπ
  have := hσ
  have := hK
  IsUnipotentLift π σ _ jS → IsUnipotentLift π σ _ jT →
  IsMaximalCompactSubgroup F G K → 0 < N → IsClosedSubgroup rho →
  (∀ α ∈ I.val, schemeWeylCharacterAction fam.i (QuotientGroup.mk n) α ∈
    positiveRelativeRoots fam.i fam.ν) →
  ∀ φ : E → ℂ, (Auto I) φ →
    ∃ (k : ℕ) (ψ : Fin k → E → ℂ)
      (coeff : Fin k → ComplexCharacterParameter F (fam.P I) → ℂ)
      (D : Set (ComplexCharacterParameter F (fam.P I))),
      IsOpenDenseInCoordinates D ∧ (∀ i, (Auto J) (ψ i)) ∧
      (∀ i, IsMeromorphicInCoordinatesOn (coeff i) D) ∧
      (∀ i, HasRootHyperplanePoles ((rI).rootFunctional hA hT) (rI).unipotentRoots (coeff i) D) ∧
      ∃ R : ℝ, ∀ lam, (rI).IsRegularParameter hA hT R lam →
        inner (ct φ) (parameterRestrict pc.source.inclusion lam) =
          parameterTwist (hK J) π (fun g => ∑ i, coeff i lam * ψ i g)
            (weylParameter (fam.l I₁) pc.conjugation pc.target.projection
              (parameterRestrict pc.source.inclusion lam))

set_option maxHeartbeats 8500000 in
theorem coverFullBruhatRootExpansion :
    CoverFullBruhatRootExpansionStatement fam hK h₀ lifts hπ hσ rho hsmooth hcalc pc jS jT := by
  intro hjS hjT hKmax hN hrho hpos φ hφ
  classical
  have hle : I₁ ≤ I := (fam.le_iff_range_le I₁ I).mpr
    (SubgroupFunctor.range_le_of_factor pc.source.inclusion pc.source.inclusion_comp)
  let φ₁ := lifts.constantTerm I₁ φ
  have hφ₁ : (Auto I₁) φ₁ :=
    coverInducingConstantTermAutomorphy hπ hσ fam lifts rho hN hsmooth hcalc I I₁ hle _ φ hφ
  obtain ⟨k, ψ, coeff, D, R, hψ, hMer, hPoles, hAgree⟩ :=
    coverIntertwiningInvertedTube fam hK π σ lifts.representedRadicalLift rho hsmooth hcalc n
      hπ hσ lifts.isLift_representedRadicalLift hKmax hN hrho pc.weylLevi pc.target.section_projection φ₁ hφ₁
  obtain ⟨coeff', D', hMer', hPoles', hPull⟩ :=
    fam.exists_restrict_invertedRootCoefficients pc.source.inclusion pc.source.inclusion_comp hpos coeff D hMer hPoles
  let D₀ := ⋂ _ : Fin k, D'
  have hD₀ : IsOpenDenseInCoordinates D₀ :=
    isOpenDenseInCoordinates_iInter fun i => (hMer' i).isOpenDenseInCoordinates
  refine ⟨k, ψ, coeff', D₀, hD₀, hψ, fun i => (hMer' i).mono' hD₀ (iInter_subset _ i),
    fun i => (hPoles' i).mono (iInter_subset _ i), R, fun lam hlam => ?_⟩
  let mu := parameterRestrict pc.source.inclusion lam
  obtain ⟨hmu, hOp⟩ := hAgree mu
    (fam.isInvertedRootRegular_parameterRestrict pc.source.inclusion pc.source.inclusion_comp hpos hlam)
  refine (fullPieceIntegral_eq fam hK h₀ lifts hπ pc jS jT hjS hjT φ mu).trans ?_
  funext g
  let wp := weylParameter (fam.l I₁) pc.conjugation pc.target.projection mu
  change _ = (∑ i, coeff' i lam * ψ i g) * (hK J).heightPower wp (π g)
  have hCoeff (i : Fin k) : coeff' i lam = coeff i mu := hPull i lam hmu
  have hExpand : op φ₁ mu g = ∑ i, coeff i mu * ψ i g := hOp g
  rw [show (∑ i, coeff' i lam * ψ i g) = ∑ i, coeff i mu * ψ i g by simp only [hCoeff], ← hExpand]
  unfold intertwiningOperator
  rw [mul_right_comm, (hK J).heightPower_neg_mul, one_mul]
  rfl

end Langlands.Covering.CentralCover
