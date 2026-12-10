import Langlands.Covering.CentralCoverFullBruhatExponents
import Langlands.Global.AdelicIntertwiningIdentity
import Langlands.Global.AdelicIntertwiningStandardizationProof

/-! The identity Bruhat integral in a nested covering constant term. -/

noncomputable section

open AlgebraicGeometry CategoryTheory MeasureTheory
open scoped CategoryTheory.MonObj

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.Covering.CentralCover

open Langlands.GroupScheme Langlands.Global AdelicGroupPoints EisensteinConstantTerm StandardParabolicFamily
open Langlands.Automorphic.GroupSchemeFunctions (innerAdelicPoint)

universe u v

section Identity

variable {F : Type u} [Field F] [NumberField F]
  {G P U : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom] [IsAffine P.X.left] [IsAffine U.X.left]
  {p : P ⟶ G} [IsClosedImmersion p.hom.hom.left] (iU : U ⟶ P)
  [IsClosedImmersion (iU ≫ p).hom.hom.left]
  {E : Type v} [Group E] [TopologicalSpace E]
  {π : E →* AdelicGroupPoints F G} {σ : rationalSubgroup F G →* E}
  {j : AdelicSubgroupPoints.adelicPoints F G (SubgroupFunctor.range (iU ≫ p)) →* E}
  (hj : IsUnipotentLift π σ _ j)
  {K : Subgroup (AdelicGroupPoints F G)} (hK : IsIwasawaCompact p K)

include hj in
/-- The identity covering intertwiner is the original twist on radical-invariant functions. -/
theorem coverIntertwiningIntegral_one (hU : LeviSubgroup.IsGeometricUnipotentRadical iU)
    {f : E → ℂ} (hf : ∀ a e, f (j a * e) = f e) (lam : ComplexCharacterParameter F P) :
    intertwiningIntegral hK π σ iU (iU ≫ p) j 1 f lam = parameterTwist hK π f lam := by
  have hone : innerAdelicPoint F G 1 = 1 := by
    unfold innerAdelicPoint GroupScheme.constantPoint
    rw [MonObj.comp_one]
  have hrat : rationalInnerPoint F G 1 = 1 := Subtype.ext hone
  funext e
  have hI : ∀ x, intertwiningIntegrand hK π σ iU (iU ≫ p) j 1 f lam e x =
      parameterTwist hK π f lam e := by
    intro x
    let n := (Quotient.out x : AdelicSubgroupPoints.adelicPoints F G (SubgroupFunctor.range (iU ≫ p)))
    obtain ⟨z, hz⟩ := n.property
    change map F U G (iU ≫ p) z = n.val at hz
    change parameterTwist hK π f lam ((σ (rationalInnerPoint F G 1))⁻¹ * j n * e) = _
    rw [hrat, map_one, inv_one, one_mul]
    simp only [parameterTwist, map_mul, hf, hj.lift n, ← hz]
    rw [hK.heightPower_unipotent_mul hU.1.isUnipotent iU]
  have hmass : intertwiningMeasure F p iU (iU ≫ p) (innerAdelicPoint F G 1) Set.univ = 1 := by
    rw [hone]
    let : IsProbabilityMeasure (intertwiningMeasure F p iU (iU ≫ p) 1) :=
      intertwiningMeasure_one_isProbabilityMeasure iU hU
    exact measure_univ
  simp only [intertwiningIntegral, hI, integral_const, Measure.real_def, hmass,
    ENNReal.toReal_one, one_smul]

end Identity

variable {F : Type u} [Field F] [NumberField F]
  {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom] [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
  {fam : StandardParabolicFamily F G} {I J : StandardIndex F G fam.i fam.ν}
  {w : normalizerPoints fam.i} (pc : StandardBruhatPiece fam I J J J w)
  {K : Subgroup (AdelicGroupPoints F G)} (hK : IsIwasawaCompact (fam.p I) K)
  (hK' : IsIwasawaCompact (pc.source.inclusion ≫ fam.p I) K)
  {E : Type v} [Group E] [TopologicalSpace E] [IsTopologicalGroup E]
  {π : E →* AdelicGroupPoints F G} {σ : rationalSubgroup F G →* E}
  (hπ : IsFiniteCentralCovering π) (hσ : IsRationalLift π σ)

attribute [local instance] StandardParabolicFamily.isClosedImmersion_p

variable [IsClosedImmersion (fam.iU J ≫ pc.source.inclusion ≫ fam.p I).hom.hom.left]
  [IsClosedImmersion (fam.iU J ≫ pc.target.inclusion ≫ fam.p J).hom.hom.left]
  {jI : parabolicUnipotentImage F (fam.p I) (fam.iU I) →* E}
  (hjI : IsUnipotentLift π σ _ jI)
  {jS : AdelicSubgroupPoints.adelicPoints F G
    (SubgroupFunctor.range (fam.iU J ≫ pc.source.inclusion ≫ fam.p I)) →* E}
  {jT : AdelicSubgroupPoints.adelicPoints F G
    (SubgroupFunctor.range (fam.iU J ≫ pc.target.inclusion ≫ fam.p J)) →* E}
  {jJ : AdelicSubgroupPoints.adelicPoints F G (SubgroupFunctor.range (fam.iU J ≫ fam.p J)) →* E}
  (hjS : IsUnipotentLift π σ _ jS) (hjT : IsUnipotentLift π σ _ jT)
  (hjJ : IsUnipotentLift π σ _ jJ)

local notation "u′" => (fam.iU J ≫ pc.source.inclusion ≫ fam.p I)
local notation "v′" => (fam.iU J ≫ pc.target.inclusion ≫ fam.p J)
local notation "u" => (fam.iU J ≫ fam.p J)

set_option maxHeartbeats 1500000 in
/-- The identity piece with both intersections equal to the tested parabolic
is its constant term of the twisted inducing function. -/
def CoverIdentityBruhatPieceStatement : Prop :=
  have := hπ
  have := hσ
  have := hjI
  have := hjS
  have := hjT
  have := hjJ
  have := ‹IsTopologicalGroup E›
  w.val = 1 → ∀ φ : E → ℂ, Continuous φ →
    IsLeftInvariantUnder (parabolicCoverSubgroup σ (fam.iU I) (fam.l I) jI) φ →
    ∀ lam : ComplexCharacterParameter F (fam.P I),
      intertwiningIntegral hK' π σ (fam.iU J) v′ jT w.val
        (coverSubgroupConstantTerm u′ jS φ) (parameterRestrict pc.source.inclusion lam) =
      coverSubgroupConstantTerm u jJ (parameterTwist hK π φ lam)

set_option maxHeartbeats 1900000 in
theorem coverIdentityBruhatPiece : CoverIdentityBruhatPieceStatement
    pc hK hK' hπ hσ hjI hjS hjT hjJ := by
  intro hw φ hφc hφ lam
  have hp := pc.source.inclusion_comp
  have hv : v′ = u := by rw [pc.target.inclusion_comp]
  let hKJ : IsIwasawaCompact (fam.p J) K := hK'.of_range_eq (by rw [hp])
  obtain ⟨jS₁, jT₁, hjS₁, hjT₁, hEq⟩ := exists_coverIntertwiningConstantTerm_congr (fam.iU J)
    hK' hKJ w.val hp hv jS jT hjS hjT
  have hU := fam.isUnipotentRadical J
  let : LocallyOfFiniteType (fam.U J).X.hom := (show IsClosedSubgroup u from fam.closedU J).locallyOfFiniteType
  have hLift {j : AdelicSubgroupPoints.adelicPoints F G (SubgroupFunctor.range u) →* E}
      (hj : IsUnipotentLift π σ _ j) : j = jJ := by
    have he := unipotentLift_eq_of_le hπ u hU.1.isUnipotent le_rfl hj.lift hjJ.lift
    exact he.trans (MonoidHom.ext fun _ => rfl)
  have hLe : SubgroupFunctor.range (fam.p J) ≤ SubgroupFunctor.range (fam.p I) :=
    SubgroupFunctor.range_le_of_factor pc.source.inclusion hp
  have hR (a : AdelicSubgroupPoints.rationalSubgroup F G (SubgroupFunctor.range u)) (e : E) :
      φ (jJ a.val * e) = φ e := by
    have ha := (mem_rationalSubgroup_range_iff u a.val).mp a.property
    have haP := rationalImage_le_of_range_le (fam.p J) (fam.p I) hLe
      (rationalImage_comp_le (fam.iU J) (fam.p J) ha)
    have haG := rationalImage_le_rationalSubgroup (fam.p I) haP
    rw [hjJ.rational a.val haG]
    exact hφ _ (rationalLift_mem_parabolicCoverSubgroup hjI (fam.isCompatible I).levi
      (fam.isUnipotentRadical I) ⟨_, haG⟩ haP) e
  have hQ := AdelicSubgroupPoints.compactSpace_rationalQuotient_range_unipotent F u
    hU.1.smooth hU.1.connectedSpace hU.1.isUnipotent
  have hInv := (coverConstantTermContinuity F G (fam.U J) u hQ E jJ hjJ.continuous φ hφc hR).2
  rw [(hEq φ (parameterRestrict pc.source.inclusion lam)).1, hLift hjS₁, hLift hjT₁, hw,
    coverIntertwiningIntegral_one (fam.iU J) hjJ hKJ hU hInv]
  funext e
  have h : hKJ.heightPower (parameterRestrict pc.source.inclusion lam) (π e) =
      hK.heightPower lam (π e) :=
    hK.heightPower_restrict_of_comp_eq hKJ pc.source.inclusion hp lam (π e)
  unfold parameterTwist coverSubgroupConstantTerm
  rw [h, ← integral_mul_const]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
  let n : AdelicSubgroupPoints.adelicPoints F G (SubgroupFunctor.range u) := Quotient.out x
  change φ (jJ n * e) * hK.heightPower lam (π e) =
    φ (jJ n * e) * hK.heightPower lam (π (jJ n * e))
  rw [map_mul, hjJ.lift]
  obtain ⟨z, hz⟩ := n.property
  change map F (fam.U J) G u z = n.val at hz
  have hPower := hK.heightPower_unipotent_mul hU.1.isUnipotent (fam.iU J ≫ pc.source.inclusion)
    lam z (π e)
  rw [Category.assoc, hp, hz] at hPower
  rw [hPower]

end Langlands.Covering.CentralCover
