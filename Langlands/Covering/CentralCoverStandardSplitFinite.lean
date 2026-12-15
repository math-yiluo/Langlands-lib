import Langlands.Covering.CentralCoverParabolicSplitExponents
import Langlands.Covering.CentralCoverRelativeCuspidalConstantTerm

/-! Split finiteness of standard constant terms from the enveloping center -/

noncomputable section

open AlgebraicGeometry CategoryTheory Multiplicative
open scoped CategoryTheory.MonObj

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.Covering.CentralCover

open Langlands.GroupScheme Langlands.Global AdelicGroupPoints RepresentationGrowth PositiveRealTorus
open Langlands.Automorphic.GroupSchemeFunctions (AdelicDifferentialCommutator)

universe u v

variable {F : Type u} [Field F] [NumberField F]
  {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom] [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
  (fam : StandardParabolicFamily F G) (J : StandardIndex F G fam.i fam.ν)
  {E : Type v} [Group E] [TopologicalSpace E] [IsTopologicalGroup E]
  {π : E →* AdelicGroupPoints F G} {σ : rationalSubgroup F G →* E}
  (hπ : IsFiniteCentralCovering π)

attribute [local instance] StandardParabolicFamily.isClosedImmersion_p StandardParabolicFamily.closedU
  StandardParabolicFamily.affineU StandardParabolicFamily.affineP

local notation "P" => fam.P J
local notation "M" => fam.M J
local notation "U" => fam.U J
local notation "qL" => (fam.l J ≫ fam.p J)
local notation "rad" => (fam.iU J ≫ fam.p J)
local notation "iL" => ContinuousMonoidHom.toMonoidHom (AdelicGroupPoints.map F M G qL)

set_option maxHeartbeats 2800000

/-- Finiteness of the positive split orbit span of a standard constant term. -/
def CoverStandardRadicalLifts.HasFiniteSplitConstantTerm
    (j : CoverStandardRadicalLifts fam π σ) (f : E → ℂ) : Prop :=
  FiniteDimensional ℂ (coverSplitTranslateSpan fam π J (j.constantTerm J f))

include hπ

/-- Center finiteness of a smooth rationally invariant function suffices for
finite-dimensionality of the positive split translates of each constant term. -/
theorem CoverStandardRadicalLifts.finite_splitTranslateSpan_of_centerFinite
    (j : CoverStandardRadicalLifts fam π σ) {d : ℕ} (hG : SmoothOfRelativeDimension d G.X.hom)
    (hc : AdelicDifferentialCommutator F G hG) {f : E → ℂ} (hf : IsSmoothFunction π f)
    (hi : IsLeftInvariantUnder σ.range f) (hz : IsCenterFinite hG hc π f) :
    j.HasFiniteSplitConstantTerm fam J f := by
  unfold HasFiniteSplitConstantTerm
  have hP := (fam.isCompatible J).parabolic
  have hU := fam.isUnipotentRadical J
  have hL := (fam.isCompatible J).levi
  have hMr := hL.isConnectedReductive
  let : IsAffineHom (M).X.hom := hMr.isAffineHom
  let : IsAffine (M).X.left := isAffine_of_isAffineHom (M).X.hom
  let : IsAffineHom fam.T.toGrp.X.hom := fam.maximalSplit.1.1.isAffineHom
  let : IsAffine fam.T.toGrp.X.left := isAffine_of_isAffineHom fam.T.toGrp.X.hom
  let : IsClosedImmersion (fam.l J).hom.hom.left := hL.isClosedSubgroup
  let : IsClosedImmersion (qL).hom.hom.left := by
    change IsClosedImmersion ((fam.l J).hom.hom.left ≫ (fam.p J).hom.hom.left)
    infer_instance
  let hM := hMr.smoothDimension_spec
  have hcompact := AdelicSubgroupPoints.compactSpace_rationalQuotient_range_unipotent F rad
    hU.1.smooth hU.1.connectedSpace hU.1.isUnipotent
  have hj := j.isLift_representedRadicalLift J
  have hrat (a : AdelicSubgroupPoints.rationalSubgroup F G (SubgroupFunctor.range rad)) (e : E) :
      f (j.representedRadicalLift J a.val * e) = f e := by
    have ha := rationalImage_le_rationalSubgroup rad
      ((mem_rationalSubgroup_range_iff rad a.val).mp a.property)
    rw [hj.rational a.val ha]
    exact hi _ ⟨_,rfl⟩ e
  obtain ⟨hct,I,hI,hAnn⟩ := coverConstantTerm_leviCenterAnnihilation (fam.p J) (fam.iU J)
    (fam.l J) fam.connectedReductive hP hU hL (hL.isIso_subgroupMultiplication_of_radical hU)
    hcompact hG hM hc hπ _ hj.continuous hj.lift hf hz hrat
  have hfin := coverPositiveLeviTranslations F G M fam.T qL (fam.torus J) fam.i
    (fam.torus_comp J) fam.maximalSplit.1.1 hMr _ _ hG hM hc E π hπ _ hct I hI
    (fun z hz => funext (hAnn z hz))
  rw [j.coverSubgroupConstantTerm_representedRadicalLift J f] at hfin
  let B := (positiveCentralTorusPoints fam.T fam.i qL).comap π
  let V := Submodule.span ℂ (Set.range fun b : B => fun e => j.constantTerm J f (b.val * e))
  have : FiniteDimensional ℂ V := hfin
  refine Submodule.finiteDimensional_of_le (S₂ := V) (Submodule.span_mono ?_)
  rintro _ ⟨b,rfl⟩
  obtain ⟨t,ht⟩ := coverPositiveSplit_exists_torusPoint fam J b.property
  have hB : b.val ∈ B := by
    refine ⟨⟨t.val,t.property,ht⟩,?_⟩
    rintro _ ⟨m,rfl⟩
    obtain ⟨x,hx⟩ := hπ.surjective (map F M G qL m)
    have h := coverPositiveSplit_commute_levi fam J hπ b.property (⟨(x,m),hx⟩ : CoverPullback π iL)
    change Commute b.val x at h
    rw [← hx]
    exact (h.map π).eq.symm
  exact ⟨⟨b.val,hB⟩,rfl⟩

end Langlands.Covering.CentralCover
