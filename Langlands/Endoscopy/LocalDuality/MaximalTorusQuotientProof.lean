import Langlands.Endoscopy.LocalDuality.MaximalTorusQuotient
import Langlands.Endoscopy.LocalDuality.TorusRestrictionProof

/-! # The integral coroot kernel for a maximal torus -/

noncomputable section

universe u

set_option backward.isDefEq.respectTransparency false

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.GroupScheme.AlgebraicFundamentalGroup.Choice

variable {F K : Type u} [Field F] [Field K] [Algebra F K]
  {G : GroupScheme (Spec (CommRingCat.of F))}

/-- A maximal torus of the geometric cover that maps into the chosen torus
identifies with its full preimage, compatibly with projection to the torus. -/
private theorem exists_preimage_iso (a : Choice F G)
    {S : CommGroupScheme (Spec (CommRingCat.of K))}
    {j : S.toGrp ⟶ (GroupScheme.baseChange (algebraBaseMap F K)).obj a.cover}
    (hj : IsMaximalTorus j)
    (t : S ⟶ (CommGroupScheme.baseChange (algebraBaseMap F K)).obj a.torus)
    (ht : j ≫ (GroupScheme.baseChange (algebraBaseMap F K)).map a.covering ≫
        (GroupScheme.baseChange (algebraBaseMap F K)).map a.derivedInclusion =
      CommGroupScheme.groupHom t ≫ (GroupScheme.baseChange (algebraBaseMap F K)).map a.inclusion) :
    ∃ e : S ≅ (CommGroupScheme.baseChange (algebraBaseMap F K)).obj a.scTorus,
      e.hom ≫ (CommGroupScheme.baseChange (algebraBaseMap F K)).map a.scToTorus = t := by
  let b := algebraBaseMap F K
  let B := GroupScheme.baseChange b
  let T := (CommGroupScheme.baseChange b).obj a.scTorus
  have hpb := (IsPullback.of_hasPullback (a.covering ≫ a.derivedInclusion) a.inclusion).map B
  rw [← Functor.map_comp] at ht
  let l : S.toGrp ⟶ T.toGrp := hpb.lift j (CommGroupScheme.groupHom t) ht
  have hl : l ≫ B.map a.scInclusion = j := hpb.lift_fst _ _ _
  have hc : IsClosedSubgroup a.scInclusion :=
    isClosedSubgroup_subgroupIntersectionFst _ a.isMaximal.2.1
  have : IsIso l := hj.2.2 T (B.map a.scInclusion) l a.scPreimage_isTorus.baseChange
    (hc.baseChange b) hl
  refine ⟨CommGroupScheme.isoOfGroupIso (asIso l), ?_⟩
  exact congrArg Additive.ofMul (hpb.lift_snd _ _ ht)

/-- The integral image defining a presentation of the algebraic fundamental group
is precisely the coroot span for every geometric root datum of the chosen torus. -/
theorem corootImage_eq_corootSpan [IsSepClosure F K] (hG : IsConnectedReductive G)
    (a : Choice F G) {I : Type u}
    {P : RootDatum I (characterLattice ((CommGroupScheme.baseChange (algebraBaseMap F K)).obj
      a.torus)) (a.lattice K)}
    (hP : haveI := (connectedReductiveFieldExtensionStatement F K G hG).isAffineHom
      IsRootDatumOf (T := (CommGroupScheme.baseChange (algebraBaseMap F K)).obj a.torus)
        ((GroupScheme.baseChange (algebraBaseMap F K)).map a.inclusion) P) :
    a.corootImage K = P.corootSpan ℤ := by
  refine le_antisymm ?_ (corootSpan_le_corootImage hG a hP)
  have : IsSepClosed K := IsSepClosure.sep_closed F
  have hsplit := toriAreSplit_of_isSepClosed K
  have hGK := connectedReductiveFieldExtensionStatement F K G hG
  have := hGK.isAffineHom
  have := hGK.smooth
  have hcov := a.isCover.fieldBaseChange K
  have hD := hcov.isSimplyConnectedCover.isSemisimple.isConnectedReductive
  have := hD.isAffineHom
  have := hD.smooth
  have hi := isMaximalSplitTorus_baseChange (E := K) hG a
  obtain ⟨SD, j, e, hj, -, hje, SC, iC, f, hiC, hiCπ, -, hcomp, -⟩ :=
    simplyConnectedDerivedCoverSplitTorus K _ _ _ _ _ hcov _ _ hi
  have hjmax := hj.isMaximalTorus hsplit
  have hiCmax := hiC.isMaximalTorus hsplit
  obtain ⟨w, hw⟩ := a.exists_preimage_iso hiCmax (f ≫ e) hcomp
  obtain ⟨L, _, U, hU, -⟩ := rootDatumExistence K _ hD SD hj.1.1 j hjmax
  have hrange := hcov.isSimplyConnectedCover.isCentralIsogeny.range_cocharacterMapInt_eq_corootSpan
    hcov.isSimplyConnectedCover.isSimplyConnected hD hiC.1.1 hj.1.1 hiCmax hjmax f hiCπ U hU
  have hspan := IsRootDatumOf.map_derived_corootSpan_eq_coweight_zero hP hP (𝟙 _)
    (Category.comp_id _) hGK _ hcov.isDerivedSubgroup j hjmax (hi.isMaximalTorus hsplit) e
    hje.symm hi.1.1 hj.1.1 hi.1.2 hU 0 (by ext α; simp)
  have hzero : {p | P.root' p 0 = 0} = Set.univ := by ext p; simp
  rw [hzero, Set.image_univ, ← hrange] at hspan
  change a.corootImage K ≤ Submodule.span ℤ (Set.range P.coroot)
  rw [← hspan]
  rintro _ ⟨ν, rfl⟩
  refine ⟨_, ⟨ν ≫ w.inv, rfl⟩, ?_⟩
  change ((ν ≫ w.inv) ≫ f) ≫ e = ν ≫ (CommGroupScheme.baseChange (algebraBaseMap F K)).map a.scToTorus
  rw [Category.assoc, ← hw, ← Category.assoc, Category.assoc ν w.inv, Iso.inv_hom_id,
    Category.comp_id]

end Langlands.GroupScheme.AlgebraicFundamentalGroup.Choice

namespace Langlands.Endoscopy.LocalDuality

open GroupScheme GroupScheme.AlgebraicFundamentalGroup

/-- The cocharacters of a maximal torus present the algebraic fundamental group
with kernel the full integral coroot span. -/
theorem maximalTorusQuotient : MaximalTorusQuotientStatement.{u} := by
  intro hfund F K _ _ _ _ T hT G hG i hi
  refine ⟨torusFundamentalMap_surjective F K T hT G hG i hfund hi, ?_⟩
  intro I P hP
  let b := chosenChoice F G hG
  let a : Choice F G := { b with torus := T, inclusion := i, isMaximal := hi }
  have hc := ((algebraicFundamentalGroupComparison F K G hG).1 a b).2.2.1
  have hmap : (torusFundamentalMap F K T hT G hG i).toLinearMap =
      (a.comparison K b).comp (a.projection K) := by
    apply LinearMap.ext
    intro ν
    have h := (hfund F K T hT).2.2 G hG a (𝟙 a.torus) ν
    rw [show CommGroupScheme.groupHom (𝟙 a.torus) = 𝟙 a.torus.toGrp from rfl,
      Category.id_comp, CategoryTheory.Functor.map_id, Category.comp_id] at h
    exact h
  rw [hmap, LinearMap.ker_comp_of_ker_eq_bot _ (LinearMap.ker_eq_bot_of_injective hc.injective)]
  exact (Submodule.ker_mkQ _).trans (a.corootImage_eq_corootSpan hG (P := P) hP)

end Langlands.Endoscopy.LocalDuality
