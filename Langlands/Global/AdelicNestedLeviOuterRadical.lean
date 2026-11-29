import Langlands.Global.CuspidalTestExpansion.ProperPiece
import Langlands.GroupScheme.Rational.LeviPreimageMultiplication
import Langlands.Representation.Exponents.ArbitraryParabolicLeviReparametrization

/-! # The outer radical and the parabolic in the outer Levi -/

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
/-- The inner factor represents the intersection of the smaller parabolic with the outer Levi. -/
theorem range_innerParabolicFactor_eq (j : t.P ⟶ fam.P L)
    (hj : j ≫ fam.p L = t.p ≫ fam.l J ≫ fam.p J) :
    j ≫ t.inclusion = t.p ≫ fam.l J ∧
      SubgroupFunctor.range j = (SubgroupFunctor.range (fam.l J)).comap t.inclusion := by
  let hPJ := (fam.isCompatible J).parabolic.isClosedSubgroup.isRepresentedBy_range
  let hPL := (fam.isCompatible L).parabolic.isClosedSubgroup
  let hInc := IsClosedSubgroup.of_comp (fam.isCompatible J).parabolic.isClosedSubgroup
    (t.inclusion_comp ▸ hPL)
  have hfac : j ≫ t.inclusion = t.p ≫ fam.l J := by
    apply hPJ.hom_ext
    simpa only [Category.assoc, t.inclusion_comp] using hj
  refine ⟨hfac, SubgroupFunctor.ext (fun X => ?_)⟩
  ext x
  simp only [SubgroupFunctor.mem_range, SubgroupFunctor.mem_comap]
  constructor
  · rintro ⟨y, rfl⟩
    refine ⟨y ≫ t.p.hom.hom, ?_⟩
    simp only [Category.assoc, ← Grp.comp_hom_hom, hfac]
  · rintro ⟨m, hm⟩
    have hmem : x ≫ t.inclusion.hom.hom ∈ (SubgroupFunctor.range t.inclusion).carrier X :=
      ⟨x, rfl⟩
    rw [t.pullback_eq, SubgroupFunctor.mem_comap, ← hm, Category.assoc,
      t.section_projection_hom, Category.comp_id] at hmem
    obtain ⟨y, hy⟩ := SubgroupFunctor.mem_range.mp hmem
    refine ⟨y, hInc.isRepresentedBy_range.1.right_cancellation _ _ ?_⟩
    rw [Category.assoc, ← Grp.comp_hom_hom, hfac, Grp.comp_hom_hom, ← Category.assoc, hy, hm]

/-- The radical of the outer parabolic is a factor of the smaller standard parabolic,
with complementary factor the parabolic in the outer Levi. -/
def OuterRadicalFactorizationStatement : Prop :=
  ∀ (j : t.P ⟶ fam.P L), j ≫ fam.p L = t.p ≫ fam.l J ≫ fam.p J →
    ∃ u : fam.U J ⟶ fam.P L, u ≫ t.inclusion = fam.iU J ∧ IsIso (subgroupMultiplication j u)

omit [NumberField F] in
set_option maxHeartbeats 1350000 in
theorem outerRadicalFactorization : t.OuterRadicalFactorizationStatement := by
  intro j hj
  obtain ⟨hfac, hRange⟩ := t.range_innerParabolicFactor_eq j hj
  let hJ := fam.isCompatible J
  let hp := hJ.parabolic.isClosedSubgroup
  let hl := hJ.levi.isClosedSubgroup
  let hr := fam.isUnipotentRadical J
  let r : ParabolicRootPresentation (fam.p J) (fam.l J) (fam.a J) :=
    ⟨⟨fam.T, fam.i, fam.ν, J.val, fam.f J⟩, hJ⟩
  let : Smooth (fam.P J).X.hom := hJ.parabolic.smooth
  let : IsAffineHom (fam.P J).X.hom := hp.isAffineHom
  let : ConnectedSpace (fam.P J).X.left := hJ.levi.connectedSpace
  have hU := range_normalUnipotent_le_nestedParabolic (fam.p L) (fam.p J) t.inclusion
    (fam.iU J) (fam.isCompatible L).parabolic hp t.inclusion_comp hr
  let hi := IsClosedSubgroup.of_comp hp
    (t.inclusion_comp ▸ (fam.isCompatible L).parabolic.isClosedSubgroup)
  let u := hi.isRepresentedBy_range.factorHom (fam.iU J) hU
  have hu : u ≫ t.inclusion = fam.iU J := hi.isRepresentedBy_range.factorHom_comp _ _
  have hjClosed : IsClosedSubgroup j :=
    IsClosedSubgroup.of_comp hi (hfac ▸ t.parabolic.isClosedSubgroup.comp hl)
  let s := SubgroupPreimage.inclusion t.inclusion (fam.l J)
  let hs := SubgroupPreimage.isClosedSubgroup t.inclusion (fam.l J) hl
  let e : t.P ≅ SubgroupPreimage.groupScheme t.inclusion (fam.l J) :=
    SubgroupFunctor.IsRepresentedBy.isoOfIsRepresentedBy
      ⟨hjClosed.mono_overHom, hRange⟩ ⟨hs.mono_overHom, SubgroupPreimage.range_inclusion _ _⟩
  have he : e.hom ≫ s = j := SubgroupFunctor.IsRepresentedBy.isoOfIsRepresentedBy_hom_comp _ _
  let : IsIso (subgroupMultiplication (fam.iU J) (fam.l J)) :=
    (isIso_subgroupMultiplication_reverse_iff _ _).mp
      (Langlands.Plancherel.parabolicRadical_isIso_subgroupMultiplication r fam.connectedReductive hr)
  have hm := isIso_subgroupMultiplication_preimage t.inclusion (fam.iU J) (fam.l J) u hu
  have hm' := (isIso_subgroupMultiplication_reverse_iff u s).mp hm
  have h := isIso_subgroupMultiplication_iso_comp e hm'
  rw [he] at h
  exact ⟨u, hu, h⟩

end Langlands.Global.StandardParabolicFamily.NestedLeviParabolic
