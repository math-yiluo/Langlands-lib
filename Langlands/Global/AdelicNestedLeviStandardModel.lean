import Langlands.Global.AdelicNestedLeviOuterRadical
import Langlands.Global.AdelicNestedSplitComponents
import Langlands.GroupScheme.Rational.LeviAmbientTransport

/-! # The common standard Levi inside a nested parabolic -/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

set_option autoImplicit false

namespace Langlands.Global.StandardParabolicFamily.NestedLeviParabolic

open Langlands.GroupScheme

variable {F : Type u} [Field F] [NumberField F]
  {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom] [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
  {fam : StandardParabolicFamily F G} {L J : StandardIndex F G fam.i fam.ν}
  (t : NestedLeviParabolic fam L J)

omit [NumberField F] in
/-- The parabolic in the outer Levi represents the pullback of the smaller parabolic
along the outer Levi inclusion into the ambient group. -/
theorem range_innerParabolic_eq (j : t.P ⟶ fam.P L)
    (hj : j ≫ fam.p L = t.p ≫ fam.l J ≫ fam.p J) :
    SubgroupFunctor.range t.p =
      (SubgroupFunctor.range (fam.p L)).comap (fam.l J ≫ fam.p J) := by
  let hJ := (fam.isCompatible J).parabolic.isClosedSubgroup.isRepresentedBy_range
  have hJcomp : t.inclusion.hom.hom ≫ (fam.p J).hom.hom = (fam.p L).hom.hom := by
    rw [← Grp.comp_hom_hom, t.inclusion_comp]
  apply SubgroupFunctor.ext
  intro X
  ext m
  simp only [SubgroupFunctor.mem_range, SubgroupFunctor.mem_comap]
  constructor
  · rintro ⟨y, rfl⟩
    refine ⟨y ≫ j.hom.hom, ?_⟩
    simp only [Category.assoc, ← Grp.comp_hom_hom, hj]
  · rintro ⟨y, hy⟩
    have h : y ≫ t.inclusion.hom.hom = m ≫ (fam.l J).hom.hom := by
      let : Mono (fam.p J).hom.hom := hJ.1
      apply (cancel_mono (fam.p J).hom.hom).mp
      simpa only [Category.assoc, Grp.comp_hom_hom, hJcomp] using hy
    have hmem : m ≫ (fam.l J).hom.hom ∈ (SubgroupFunctor.range t.inclusion).carrier X := ⟨y, h⟩
    rw [t.pullback_eq, SubgroupFunctor.mem_comap, Category.assoc,
      t.section_projection_hom, Category.comp_id] at hmem
    exact SubgroupFunctor.mem_range.mp hmem

/-- The parabolic inside the outer Levi admits the given smaller standard Levi
as its actual rational Levi. Its intrinsic radical maps into the smaller ambient radical. -/
def NestedLeviStandardModelStatement : Prop :=
  L ≤ J → ∀ (j : t.P ⟶ fam.P L), j ≫ fam.p L = t.p ≫ fam.l J ≫ fam.p J →
    ∃ (U : GroupScheme (Spec (CommRingCat.of F))) (l : fam.M L ⟶ t.P) (iU : U ⟶ t.P),
      l ≫ j = fam.l L ∧ IsRationalLeviSubgroup l ∧
      LeviSubgroup.IsGeometricUnipotentRadical iU ∧ IsIso (subgroupMultiplication l iU) ∧
      SubgroupFunctor.range (iU ≫ t.p ≫ fam.l J ≫ fam.p J) =
        SubgroupFunctor.range (fam.l J ≫ fam.p J) ⊓ SubgroupFunctor.range (fam.iU L ≫ fam.p L)

omit [NumberField F] in
set_option maxHeartbeats 1800000 in
theorem nestedLeviStandardModel : t.NestedLeviStandardModelStatement := by
  intro hLJ j hj
  let hL := fam.isCompatible L
  let hJ := fam.isCompatible J
  let r : ParabolicRootPresentation (fam.p L) (fam.l L) (fam.a L) :=
    ⟨⟨fam.T, fam.i, fam.ν, L.val, fam.f L⟩, hL⟩
  have hmul := Langlands.Plancherel.parabolicRadical_isIso_subgroupMultiplication r fam.connectedReductive
    (fam.isUnipotentRadical L)
  obtain ⟨P', M', U', p', l', u', hp', hu', hl', hm', hpRange, hlRange, huRange⟩ :=
    representedParabolicLeviIntersection F G fam.connectedReductive (fam.P J) (fam.M J)
      (fam.P L) (fam.M L) (fam.U L) (fam.p J) (fam.l J) hJ.parabolic hJ.levi
      (fam.p L) (fam.l L) (fam.iU L) hL.parabolic hL.levi (fam.isUnipotentRadical L) hmul
      fam.T fam.i fam.maximalSplit ⟨fam.torus J, fam.torus_comp J⟩
      ⟨fam.torus L, fam.torus_comp L⟩
  let : Mono (fam.l J ≫ fam.p J).hom.hom :=
    (hJ.levi.isClosedSubgroup.comp hJ.parabolic.isClosedSubgroup).mono_overHom
  have hPre : SubgroupFunctor.range p' =
      (SubgroupFunctor.range (fam.p L)).comap (fam.l J ≫ fam.p J) :=
    SubgroupFunctor.range_eq_comap_of_range_comp_eq_inf p' (fam.l J ≫ fam.p J)
      (SubgroupFunctor.range (fam.p L)) (by simpa only [Category.assoc] using hpRange)
  let hPmodel := hp'.isClosedSubgroup.isRepresentedBy_range
  let eP : P' ≅ t.P := hPmodel.isoOfIsRepresentedBy
    ⟨t.parabolic.isClosedSubgroup.mono_overHom, (t.range_innerParabolic_eq j hj).trans hPre.symm⟩
  have heP : eP.hom ≫ t.p = p' :=
    SubgroupFunctor.IsRepresentedBy.isoOfIsRepresentedBy_hom_comp _ _
  have hnest : SubgroupFunctor.range (fam.l L ≫ fam.p L) ≤
      SubgroupFunctor.range (fam.l J ≫ fam.p J) := by
    rw [← fam.nestedLeviHom_comp hLJ]
    exact SubgroupFunctor.range_comp_le _ _
  have hLm : SubgroupFunctor.range (l' ≫ p' ≫ fam.l J ≫ fam.p J) =
      SubgroupFunctor.range (fam.l L ≫ fam.p L) := by
    rw [hlRange]
    exact SubgroupFunctor.ext fun X => inf_eq_right.mpr (hnest X)
  let hLM := (hL.levi.isClosedSubgroup.comp hL.parabolic.isClosedSubgroup).isRepresentedBy_range
  let hLmodel := (((hl'.isClosedSubgroup.comp hp'.isClosedSubgroup).comp hJ.levi.isClosedSubgroup).comp
    hJ.parabolic.isClosedSubgroup)
  let eM : fam.M L ≅ M' := hLM.isoOfIsRepresentedBy
    ⟨by simpa only [Category.assoc] using hLmodel.mono_overHom, hLm⟩
  have heM : eM.hom ≫ l' ≫ p' ≫ fam.l J ≫ fam.p J = fam.l L ≫ fam.p L :=
    SubgroupFunctor.IsRepresentedBy.isoOfIsRepresentedBy_hom_comp _ _
  let l := (eM.hom ≫ l') ≫ eP.hom
  let iU := u' ≫ eP.hom
  have hl : l ≫ j = fam.l L := by
    apply hL.parabolic.isClosedSubgroup.isRepresentedBy_range.hom_ext
    simp only [Category.assoc, hj, l]
    rw [← Category.assoc eP.hom t.p, heP]
    exact heM
  have hm : IsIso (subgroupMultiplication l iU) := by
    have := isIso_subgroupMultiplication_iso_comp eM hm'
    dsimp only [l, iU]
    rw [subgroupMultiplication_postcomp]
    infer_instance
  refine ⟨U', l, iU, hl, (hl'.iso_comp eM).comp_iso eP, hu'.comp_iso eP, hm, ?_⟩
  simpa only [iU, Category.assoc, ← Category.assoc eP.hom t.p, heP] using huRange

end Langlands.Global.StandardParabolicFamily.NestedLeviParabolic
