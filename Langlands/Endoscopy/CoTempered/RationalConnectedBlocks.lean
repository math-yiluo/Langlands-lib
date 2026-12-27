import Langlands.Endoscopy.CoTempered.RationalAssembledIso
import Langlands.Endoscopy.CoTempered.RationalInducedSupport

/-! # Connected Levi rank blocks and their induced rank -/

noncomputable section
set_option maxHeartbeats 2400000
set_option backward.isDefEq.respectTransparency.types false
open CategoryTheory
open scoped CategoryTheory.MonObj
universe u v

namespace Langlands.Endoscopy.CoTempered.RationalRealization
open GroupScheme Aubert.General Aubert.General.RationalPointFamily SmoothRep

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] {G : Type u} [Group G] [TopologicalSpace G]

section
variable {M : Subgroup G} (E : RationalRealization F M)

/-- The rank subspace as a subrepresentation of the connected group itself. -/
def connectedPart (A : SmoothRep.{0,u,max (u+1) v} ℂ M) (i : E.RankIndex) :
    Subrepresentation A.representation where
  toSubmodule := E.rankSpace.{u,v} i.val A
  apply_mem_toSubmodule h x hx := by
    intro s hs Y r f
    rw [Representation.IntertwiningMap.isIntertwining, hx s hs Y r f, map_zero]

/-- The direct sum by support rank for a connected Levi in subgroup coordinates. -/
theorem connectedDecomposition : Renard.IsCategoryDecomposition
    (fun i : E.RankIndex => E.rankProperty.{u,v} i.val) := by
  classical
  constructor
  · intro X
    let W := E.connectedPart.{u,v} X
    let Y (i : E.RankIndex) := SmoothRep.subrepresentation X (W i)
    have hY (i : E.RankIndex) : E.rankProperty.{u,v} i.val (Y i) :=
      rank_of_range_le (SmoothRep.subtype X (W i)) (subtype_injective X _) (fun x => x.property)
    refine ⟨Y, fun i => SmoothRep.subtype X (W i), hY, ⟨cofanIsColimitOfBijective Y _ ?_⟩⟩
    have hind : iSupIndep (fun i => (W i).toSubmodule) := by
      apply iSupIndep_of_no_common_irreducibleSubquotient (A := X) W
      intro i j h π hπ h₁ h₂
      have hirr := (isIrreducible_pullbackFunctor_obj_iff E.equiv π).mpr hπ
      obtain ⟨I, hi, hI⟩ := hY i (E.rep π) hirr (h₁.pullback E.equiv)
      obtain ⟨J, hj, hJ⟩ := hY j (E.rep π) hirr (h₂.pullback E.equiv)
      have e := E.chart.series_card_eq.{u,v} (A := E.rep π) (B := E.rep π) hI hJ
        (fun _ => LinearEquiv.refl ℂ _)
      exact h (Fin.ext (hi.symm.trans (e.trans hj)))
    have htop : (⨆ i, (W i).toSubmodule) = ⊤ := E.rankSpace_spans.{u,v} X
    exact DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top hind htop
  · intro i j h X Y hX hY f
    exact rank_hom_zero hX hY (fun e => h (Fin.ext e)) f

end

namespace OppositeParabolicData
variable [LocallyCompactSpace G] [NonarchimedeanGroup G]
    {E : RationalRealization F G} (P : E.OppositeParabolicData)
    {Z : Type u} [Group Z] [TopologicalSpace Z] (e : P.M ≃ₜ* Z)

local notation "L" => Standard.leviScheme E.chart.i E.chart.ν (rootSet E.chart.i E.chart.ν P.K)

/-- A connected Levi coefficient of pure rank induces in that same rank,
including when the coefficient has several constituents. -/
theorem inductionRank_of_rank {t : ℕ} {A : SmoothRep.{0,u,max (u+1) v} ℂ Z}
    (ha : A.HasFiniteLength) (hr : (P.realizeLevi e).rankProperty.{u,v} t A) :
    P.inductionRank.{u,v} e t A := by
  let : AlgebraicGeometry.IsAffineHom (L).X.hom := P.leviChart.affineHom
  let : TopologicalSpace (L).rationalPoints := P.leviChart.top
  let b := leviRationalPointHomeomorph E.chart.i E.chart.ν P.K
  let B := pullback e A
  let W := pullback P.leviEquiv B
  let T := canonicalStandardInductionFunctor.{u,max (u+1) v} E.chart.reductive E.chart.i
    E.chart.ν E.chart.maximal E.chart.generic P.K
  let c : P.inductionFunctor.{u,v}.obj B ≅ pullback E.equiv.symm (T.obj W) :=
    P.inductionFunctor.mapIso ((pullbackEquivalence P.leviEquiv).unitIso.app B) ≪≫
      (P.inductionChartIso.{u,v}.app W).symm
  let f : E.rep (P.inductionFunctor.{u,v}.obj B) ≅ T.obj (pullback b.symm (pullback b W)) :=
    (pullbackFunctor E.equiv).mapIso c ≪≫ (pullbackEquivalence E.equiv).counitIso.app (T.obj W) ≪≫
      T.mapIso ((pullbackEquivalence b).unitIso.app W)
  have h := rationalStandardInduction_finiteRank.{u,v} E.chart.reductive E.chart.i E.chart.ν
    E.chart.maximal E.chart.generic P.K t (pullback b W)
    ⟨pullbackFunctor_preservesFiniteLength (P.realizeLevi e).equiv A ha, hr⟩
  refine ⟨ha, ?_⟩
  intro π hπ hq
  exact h.2 π hπ (IsSubquotient.of_iso_right hq f)

end OppositeParabolicData
end Langlands.Endoscopy.CoTempered.RationalRealization
