import Langlands.Global.AdelicIntrinsicStandardFamily
import Langlands.Global.CuspidalTestExpansion.ProperPiece
import Langlands.Global.AdelicSquareIntegrableHeightExpansion

/-! # The intrinsic standard presentation of a nested parabolic -/

noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.Global.StandardParabolicFamily.NestedLeviParabolic

open GroupScheme AdelicGroupPoints

variable {F : Type} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom] [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
  {fam : StandardParabolicFamily F G} {I J : StandardIndex F G fam.i fam.ν}
  (t : NestedLeviParabolic fam I J)

local notation "MG" => fam.l J ≫ fam.p J
local notation "low" => fam.intrinsicStandardFamily J
local notation "L(" h ")" => fam.intrinsicStandardIndex J I h

omit [NumberField F] in
/-- The inner parabolic represents the pullback of the smaller ambient parabolic
along the inclusion of the outer Levi. -/
theorem range_intrinsicParabolic :
    SubgroupFunctor.range t.p = (SubgroupFunctor.range (fam.p I)).comap MG := by
  have hincl : SubgroupFunctor.range (fam.p I) ≤ SubgroupFunctor.range (fam.p J) := by
    rw [← t.inclusion_comp]
    exact SubgroupFunctor.range_comp_le _ _
  have he : SubgroupFunctor.range t.inclusion =
      (SubgroupFunctor.range (fam.p I)).comap (fam.p J) := by
    let : Mono (fam.p J).hom.hom :=
      IsClosedSubgroup.mono_overHom (fam.isCompatible J).parabolic.isClosedSubgroup
    apply SubgroupFunctor.range_eq_comap_of_range_comp_eq_inf
    rw [t.inclusion_comp]
    exact SubgroupFunctor.ext fun X => (inf_eq_right.mpr (hincl X)).symm
  apply SubgroupFunctor.ext
  intro X
  ext x
  calc
    x ∈ (SubgroupFunctor.range t.p).carrier X ↔
        x ≫ (fam.l J).hom.hom ∈ (SubgroupFunctor.range t.inclusion).carrier X := by
      rw [t.pullback_eq, SubgroupFunctor.mem_comap, Category.assoc, t.section_projection_hom, Category.comp_id]
    _ ↔ _ := by
      rw [he, SubgroupFunctor.mem_comap, SubgroupFunctor.mem_comap, Grp.comp_hom_hom, Category.assoc]

omit [NumberField F] in
/-- The same outer inclusion and retraction, with the inner parabolic and Levi
from the intrinsic standard family of the outer Levi. -/
def intrinsicPresentation (h : I ≤ J) : NestedLeviParabolic fam I J := by
  let L := L(h)
  let hL := (low).isCompatible L
  have hroot := (fam.intrinsicStandardRootData J).2.2.2 I.val h
  have hp : SubgroupFunctor.range ((low).p L) = SubgroupFunctor.range t.p := by
    rw [t.range_intrinsicParabolic, hL.parabolic_eq]
    exact hroot.1.trans (congrArg (fun W => W.comap MG) (fam.isCompatible I).parabolic_eq.symm)
  have hr : SubgroupFunctor.range ((low).iU L ≫ (low).p L ≫ MG) ≤
      SubgroupFunctor.range (fam.iU I ≫ fam.p I) := by
    have he := hroot.2.2.trans
      (congrArg (fun W => W.comap MG) (fam.range_radical_eq_standardUnipotent I).symm)
    have heq : SubgroupFunctor.range ((low).iU L ≫ (low).p L) =
        (SubgroupFunctor.range (fam.iU I ≫ fam.p I)).comap MG :=
      ((low).range_radical_eq_standardUnipotent L).trans he
    intro X x hx
    obtain ⟨y, rfl⟩ := SubgroupFunctor.mem_range.mp hx
    have hy : y ≫ ((low).iU L ≫ (low).p L).hom.hom ∈
        (SubgroupFunctor.range ((low).iU L ≫ (low).p L)).carrier X := ⟨y, rfl⟩
    rw [heq, SubgroupFunctor.mem_comap] at hy
    simpa only [Grp.comp_hom_hom, Category.assoc] using hy
  let r : ParabolicRootPresentation ((low).p L) ((low).l L) ((low).a L) :=
    ⟨⟨(low).T, (low).i, (low).ν, L.val, (low).f L⟩, hL⟩
  refine ⟨t.inclusion, t.inclusion_comp, t.projection, t.section_projection,
    (low).P L, (low).M L, (low).U L, (low).p L, (low).l L, (low).iU L,
    hL.parabolic, hL.levi, (low).isUnipotentRadical L,
    Langlands.Plancherel.parabolicRadical_isIso_subgroupMultiplication
      r (low).connectedReductive ((low).isUnipotentRadical L),
    by rw [hp]; exact t.pullback_eq, hr, ?_⟩
  intro hlt htop
  exact t.proper hlt (hp.symm.trans htop)

omit [NumberField F] in
@[simp] theorem intrinsicPresentation_inclusion (h : I ≤ J) :
    (t.intrinsicPresentation h).inclusion = t.inclusion := rfl

omit [NumberField F] in
/-- The intrinsic presentation's inducing Levi is isomorphic to the ambient
inducing Levi, with the same embedding in the ambient group. -/
theorem exists_intrinsicPresentation_leviIso (h : I ≤ J) :
    ∃ c : (t.intrinsicPresentation h).M ≅ fam.M I,
      ((t.intrinsicPresentation h).l ≫ (t.intrinsicPresentation h).p) ≫ MG =
        c.hom ≫ fam.l I ≫ fam.p I :=
  ⟨fam.intrinsicNestedLeviIso J I h, (fam.intrinsicNestedLeviIso_hom_comp J I h).symm⟩

variable {K : Subgroup (AdelicGroupPoints F G)}

/-- The intrinsic parabolic has Iwasawa coverage with the inherited compact when
that compact is maximal and the ambient compact serves the minimal parabolic. -/
theorem intrinsicPresentation_isIwasawaCompact (h : I ≤ J)
    (hbot : IsIwasawaCompact (fam.p fam.bot) K)
    (hmax : IsMaximalCompactSubgroup F (fam.M J) (K.comap (map F (fam.M J) G MG).toMonoidHom)) :
    IsIwasawaCompact (t.intrinsicPresentation h).p (K.comap (map F (fam.M J) G MG).toMonoidHom) := by
  have h₀ := fam.intrinsicLevi_isIwasawaCompact J hbot hmax
  have hbot' : IsIwasawaCompact ((low).p (low).bot)
      (K.comap (map F (fam.M J) G MG).toMonoidHom) :=
    h₀.of_range_eq (((low).isCompatible (low).bot).parabolic_eq.trans
      (Standard.isRepresentedBy_parabolicHom _ _ _).2.symm).symm
  exact (low).isIwasawaCompact_of_bot hbot' (L(h))

end Langlands.Global.StandardParabolicFamily.NestedLeviParabolic
