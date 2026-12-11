import Langlands.Covering.CentralCoverConstantTermIdentitySummand
import Langlands.Covering.CentralCoverParabolicCuspidalSeparation
import Langlands.Covering.CentralCoverTopologicalConstantTermComposition

/-! # Vanishing detected by covering parabolic cuspidal pairings -/

noncomputable section

universe u v

open AlgebraicGeometry CategoryTheory
open scoped CategoryTheory.MonObj

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.Covering.CentralCover

open Langlands.GroupScheme Langlands.Global AdelicGroupPoints InfiniteAdelicGroupPoints
open Langlands.Automorphic.GroupSchemeFunctions (AdelicDifferentialCommutator)

variable {F : Type u} [Field F] [NumberField F]
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]
  [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
  {E : Type v} [Group E] [TopologicalSpace E] [IsTopologicalGroup E]
  {π : E →* AdelicGroupPoints F G} {σ : rationalSubgroup F G →* E}
  (hπ : IsFiniteCentralCovering π) (hσ : IsRationalLift π σ)
  (fam : StandardParabolicFamily F G) (lifts : CoverStandardRadicalLifts fam π σ)
  {N d : ℕ} (rho : MatrixRepresentation G (Fin N)) (hN : 0 < N)
  (hsmooth : SmoothOfRelativeDimension d G.X.hom) (hcalc : AdelicDifferentialCommutator F G hsmooth)

local notation "Idx" => StandardIndex F G fam.i fam.ν
local notation "Γ[" J "]" =>
  parabolicCoverSubgroup σ (fam.iU J) (fam.l J) (lifts.representedRadicalLift J)

attribute [local instance] StandardParabolicFamily.affineU StandardParabolicFamily.closedU

include hπ hσ hN in
/-- Taking a standard constant term preserves automorphy with the same
archimedean compact and the lifted rational Levi and radical invariances. -/
theorem coverAutomorphic_standardConstantTerm_of_rationalParabolic
    (J : Idx) {K : Subgroup (InfiniteAdelicGroupPoints F G)} {f : E → ℂ} {H : Subgroup E}
    (hf : IsCoverAutomorphicFunctionOn hsmooth hcalc π H K rho f)
    (hRat : ∀ b : AdelicGroupPoints.rationalSubgroup F G, b.val ∈ rationalImage F (fam.p J) →
      ∀ e, f (σ b * e) = f e) :
    IsCoverAutomorphicFunctionOn hsmooth hcalc π Γ[J] K rho (lifts.constantTerm J f) := by
  let jU := lifts.representedRadicalLift J
  let hjU := lifts.isLift_representedRadicalLift J
  obtain ⟨L, hL, hFix⟩ := hf.2.1.2.2
  let g : coverSmoothLevel π L := ⟨f, hf.2.1.1, hf.2.1.2.1, hFix⟩
  let S : Submodule ℂ (coverSmoothLevel π L) := ℂ ∙ g
  let gS : S := ⟨g, Submodule.mem_span_singleton_self g⟩
  obtain ⟨W, hW, _, _, hProfiles⟩ := exists_finite_coverCompactProfiles K ⟨f, hf.2.1.1⟩ hf.2.2.1
  let : FiniteDimensional ℂ W := hW
  obtain ⟨I, hI, hCenter⟩ := hf.2.2.2.1
  have hKill (z) (hz : z ∈ I) : coverSmoothLevelEnvelopingAction hπ hsmooth hcalc hL z.val g = 0 := by
    apply Subtype.ext
    funext x
    rw [coverSmoothLevelEnvelopingAction_apply]
    change _ = 0
    obtain ⟨s, hs⟩ := g.property.2.1 x
    rw [coverEnvelopingValue_of_slice hcalc hπ _ z.val hs]
    exact hCenter z hz x s hs
  have hRatS (w : coverSmoothLevel π L) (hw : w ∈ S)
      (b : AdelicGroupPoints.rationalSubgroup F G) (hb : b.val ∈ rationalImage F (fam.p J)) (x : E) :
      w.val (σ b * x) = w.val x := by
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hw
    change c * f (σ b * x) = c * f x
    rw [hRat b hb]
  have hAnn (w : coverSmoothLevel π L) (hw : w ∈ S) (z) (hz : z ∈ I) :
      coverSmoothLevelEnvelopingAction hπ hsmooth hcalc hL z.val w = 0 := by
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hw
    rw [map_smul, hKill z hz, smul_zero]
  have hProf (w : coverSmoothLevel π L) (hw : w ∈ S) : HasCoverCompactProfiles K W w.val := by
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hw
    intro x
    exact W.smul_mem c (hProfiles x)
  have hGrow (w : coverSmoothLevel π L) (hw : w ∈ S) : HasModerateGrowth rho π w.val := by
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hw
    exact (coverModerateGrowthSubmodule (π := π) rho hN).smul_mem c hf.2.2.2.2
  obtain ⟨C, hVal, hLeft, hZ, hK, hGrowth⟩ :=
    coverFixedProfileConstantTerm_of_rationalParabolic hπ hσ (fam.iU J) (fam.l J) jU hjU hsmooth hcalc rho
      (fam.isUnipotentRadical J) hN L hL K I W hW S hRatS hAnn hProf hGrow
  have hVal' : (C gS).val = lifts.constantTerm J f := by
    rw [hVal gS]
    exact lifts.coverSubgroupConstantTerm_representedRadicalLift J f
  rw [← hVal']
  let hSmooth : IsSmoothFunction π (C gS).val :=
    ⟨(C gS).property.1, (C gS).property.2.1, L, hL, (C gS).property.2.2⟩
  refine ⟨hLeft gS, hSmooth, (hK gS).isInfiniteSubgroupFinite K, ⟨I, hI, ?_⟩, hGrowth gS⟩
  intro z hz x s hs
  change (plotSmoothEnvelopingAction F G hsmooth hcalc z.val s).val 1 = 0
  rw [← coverEnvelopingValue_of_slice hcalc hπ hSmooth z.val hs,
    ← coverSmoothLevelEnvelopingAction_apply hπ hsmooth hcalc hL z.val (C gS) x, hZ gS z hz]
  rfl

include hπ hσ hN in
/-- Taking the standard constant term of an ambient covering automorphic function. -/
theorem coverAutomorphic_standardConstantTerm
    (J : Idx) {K : Subgroup (InfiniteAdelicGroupPoints F G)} {f : E → ℂ}
    (hf : IsCoverAutomorphicFunctionOn hsmooth hcalc π σ.range K rho f) :
    IsCoverAutomorphicFunctionOn hsmooth hcalc π Γ[J] K rho (lifts.constantTerm J f) :=
  coverAutomorphic_standardConstantTerm_of_rationalParabolic hπ hσ fam lifts rho hN hsmooth hcalc J hf
    (fun b _ => hf.1 _ ⟨b, rfl⟩)

/-- Taking the constant term along a smaller standard parabolic preserves
covering automorphy with its lifted inducing subgroup. -/
def CoverInducingConstantTermAutomorphyStatement : Prop :=
  have := ‹IsTopologicalGroup E›
  have := hπ
  have := hσ
  have := hN
  ∀ (I J : Idx), J ≤ I → ∀ (K : Subgroup (InfiniteAdelicGroupPoints F G)) (φ : E → ℂ),
    IsCoverAutomorphicFunctionOn hsmooth hcalc π Γ[I] K rho φ →
    IsCoverAutomorphicFunctionOn hsmooth hcalc π Γ[J] K rho (lifts.constantTerm J φ)

theorem coverInducingConstantTermAutomorphy :
    CoverInducingConstantTermAutomorphyStatement hπ hσ fam lifts rho hN hsmooth hcalc := by
  intro I J hJI K φ hφ
  refine coverAutomorphic_standardConstantTerm_of_rationalParabolic hπ hσ fam lifts rho hN hsmooth hcalc
    J hφ fun b hb => ?_
  have hle := (fam.le_iff_range_le J I).mp hJI
  have : Mono (fam.p I).hom.hom.left := (fam.isCompatible I).parabolic.isClosedSubgroup.mono
  let e := SubgroupFunctor.rangeFactor (fam.p J) (fam.p I) hle
  have he : e ≫ fam.p I = fam.p J := SubgroupFunctor.rangeFactor_comp _ _ hle
  have hbI : b.val ∈ rationalImage F (fam.p I) :=
    rationalImage_comp_le e (fam.p I) (he.symm ▸ hb)
  exact hφ.1 _ (rationalLift_mem_parabolicCoverSubgroup (lifts.isLift_representedRadicalLift I)
    (fam.isCompatible I).levi (fam.isUnipotentRadical I) b hbI)

/-- An automorphic function on the ambient covering is zero if all its standard
constant terms belong to their Levi cuspidal annihilators. -/
def CoverAutomorphicCuspidalVanishingStatement : Prop :=
  have := hN
  ∀ (K : Subgroup (AdelicGroupPoints F G)), IsMaximalCompactSubgroup F G K →
    (∀ J : Idx, IsIwasawaCompact (fam.p J) K) →
    ∀ f : E → ℂ, IsCoverAutomorphicFunctionOn hsmooth hcalc π σ.range
        (K.comap (ofInfinite F G).toMonoidHom) rho f →
      (∀ J, InCoverCuspidalAnnihilator hπ hσ fam rho J (lifts.constantTerm J f)) → f = 0

set_option maxHeartbeats 850000 in
theorem coverAutomorphicCuspidalVanishing :
    CoverAutomorphicCuspidalVanishingStatement hπ hσ fam lifts rho hN hsmooth hcalc := by
  intro K hK hIw f hf hTest
  have hmin : IsLeftInvariantUnder (parabolicRationalLift σ (Standard.parabolicHom fam.i fam.ν ∅)).range f := by
    rintro _ ⟨r, rfl⟩ y
    exact hf.1 _ ⟨_, rfl⟩ y
  have hfin := fam.maximalSplit.isSplitSubtorus.1.finite_simpleRelativeRoots fam.i fam.ν
  have hzero (J : Idx) : lifts.constantTerm J f = 0 := by
    refine (measure (fun J : Idx => J.val.ncard)).wf.induction
      (C := fun J => lifts.constantTerm J f = 0) J ?_
    intro J ih
    refine coverParabolicCuspidalSeparation hπ hσ fam lifts rho hN hsmooth hcalc
      J (lifts.representedRadicalLift J) (lifts.isLift_representedRadicalLift J) K hK (hIw J) _
      (coverAutomorphic_standardConstantTerm hπ hσ fam lifts rho hN hsmooth hcalc J hf) ?_ (hTest J)
    intro Q hQ
    have hinter : fam.interIndex Q J = Q := Subtype.ext (Set.inter_eq_left.mpr hQ.le)
    rw [lifts.coverStandardConstantTermComposition hπ hσ Q J f hf.2.1.1 hmin, hinter]
    exact ih Q (Set.ncard_lt_ncard hQ (hfin.subset J.2))
  have hU := fam.isUnipotentRadical fam.top
  let u := fam.iU fam.top ≫ fam.p fam.top
  let : CompactSpace (AdelicSubgroupPoints.RationalQuotient F G (SubgroupFunctor.range u)) :=
    AdelicSubgroupPoints.compactSpace_rationalQuotient_range_unipotent F u
      hU.1.smooth hU.1.connectedSpace hU.1.isUnipotent
  have hTop : coverSubgroupConstantTerm u (lifts.representedRadicalLift fam.top) f = f := by
    apply coverSubgroupConstantTerm_eq_self
    intro x e
    have hx : x = 1 := by
      obtain ⟨y, hy⟩ := x
      apply Subtype.ext
      change y = 1
      change y ∈ (SubgroupFunctor.range u).carrier _ at hy
      rw [show SubgroupFunctor.range u =
        standardUnipotent fam.i fam.ν (simpleRelativeRoots fam.i fam.ν) from
          fam.range_radical_eq_standardUnipotent fam.top, standardUnipotent_simple_eq_bot] at hy
      exact Subgroup.mem_bot.mp hy
    rw [hx, map_one, one_mul]
  exact hTop.symm.trans
    ((lifts.coverSubgroupConstantTerm_representedRadicalLift fam.top f).trans (hzero fam.top))

end Langlands.Covering.CentralCover
