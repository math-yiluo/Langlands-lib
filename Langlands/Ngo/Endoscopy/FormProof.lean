import Langlands.Ngo.Endoscopy.Form
import Langlands.GroupScheme.Reductive.PinnedDynamicTransport
import Langlands.GroupScheme.Reductive.PinnedGeometricBorel
import Langlands.GroupScheme.Reductive.SplitIsogenyRigidityReduction
import Langlands.GroupScheme.RelativeLevi.HenselianBorelReduction
import Langlands.GroupScheme.Rational.SplitRankTransport
import Langlands.GroupScheme.NormalQuotientReductiveGluing
import Langlands.GroupScheme.RelativeLevi.MultiplicationDescent
import Langlands.GroupScheme.RelativeLevi.BorelEtaleTransport
import Langlands.GroupScheme.RelativeLevi.BorelRangeTransport
import Langlands.GroupScheme.SubgroupFunctor.EtaleDescent
import Langlands.GroupScheme.SubgroupFunctor.ZariskiLocality
import Langlands.AlgebraicGeometry.SchemeFlatPropertyDescent
import Mathlib.AlgebraicGeometry.Morphisms.FlatDescent

/-! # Relative quasi-splitness of twists by pinned automorphisms -/

noncomputable section

open CategoryTheory AlgebraicGeometry Opposite
open scoped CategoryTheory.MonObj

namespace Langlands.Ngo

open GroupScheme

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

universe u v

namespace TwistedGroup

variable {X : Scheme.{u}} {D : Type v} [Group D] {ρ : EtaleRightTorsor X D}
    {Y H : GroupScheme X} {a : D →* Aut Y} (B : TwistedGroup ρ a)

/-- Reductivity descends from the group in the frame charts. -/
theorem isReductive (hY : IsReductive Y) : IsReductive B.bundle := by
  obtain ⟨𝒰, h𝒰⟩ := ρ.locally_nonempty
  have hi (i : 𝒰.I₀) : IsReductive ((GroupScheme.baseChange (𝒰.f i)).obj B.bundle) :=
    (hY.baseChange (𝒰.f i)).of_iso (B.chartIso (h𝒰 i).some).symm
  have : Smooth B.bundle.X.hom := RelativeLevi.smooth_of_etaleCover 𝒰 B.bundle
    (fun i => (hi i).smooth)
  have : IsAffineHom B.bundle.X.hom := RelativeLevi.property_of_etaleCover @IsAffineHom
    𝒰 B.bundle.X.hom (fun i => (hi i).isAffineHom)
  apply IsReductive.of_pointwise_baseChange
  intro s
  obtain ⟨i, t, rfl⟩ := 𝒰.exists_eq s
  exact ⟨𝒰.X i, 𝒰.f i, ⟨t, rfl⟩, hi i⟩

private theorem symm_naturality {S T : Over X} (f : S ⟶ T) (e : ρ.F.obj (op T))
    (x : T ⟶ B.bundle.X) :
    (B.chart (ρ.F.map f.op e)).symm (f ≫ x) = f ≫ (B.chart e).symm x := by
  apply (B.chart (ρ.F.map f.op e)).injective
  rw [MulEquiv.apply_symm_apply, B.naturality, MulEquiv.apply_symm_apply]

/-- Range invariance for constant labels suffices on disconnected tests. -/
private theorem changeFrame_mem (j : H ⟶ Y) [Mono j.hom.hom]
    (hj : ∀ d, SubgroupFunctor.range (j ≫ (a d).asIso.hom) = SubgroupFunctor.range j)
    {T : Over X} (e e' : ρ.F.obj (op T)) (x : T ⟶ B.bundle.X)
    (hx : (B.chart e').symm x ∈ (SubgroupFunctor.range j).carrier T) :
    (B.chart e).symm x ∈ (SubgroupFunctor.range j).carrier T := by
  obtain ⟨d, rfl, _⟩ := ρ.simply_transitive e e'
  let U (i : D) : T.left.Opens := ⟨{t | d t = i}, d.isLocallyConstant.isOpen_fiber i⟩
  let 𝒱 := T.left.openCoverOfIsOpenCover U (by
    apply eq_top_iff.mpr
    intro t _
    exact TopologicalSpace.Opens.mem_iSup.mpr ⟨d t, rfl⟩)
  apply (SubgroupFunctor.mem_range_iff_openCover j 𝒱 _).mpr
  intro i
  let f := SubgroupFunctor.coverMap (T := T) 𝒱 i
  have hd : d.comap f.left.base.hom =
      LocallyConstant.const (SubgroupFunctor.coverObj (T := T) 𝒱 i).left (i : D) := by
    ext t
    exact t.property
  have h := (SubgroupFunctor.range j).comp_mem f hx
  rw [← B.symm_naturality, ρ.restrict_act, hd] at h
  obtain ⟨y, hy⟩ := SubgroupFunctor.mem_range.mp h
  rw [← hj i]
  apply SubgroupFunctor.mem_range.mpr
  refine ⟨y, ?_⟩
  change y ≫ j.hom.hom ≫ (a i).asIso.hom.hom.hom = f ≫ (B.chart e).symm x
  rw [← Category.assoc, hy, ← B.symm_naturality]
  apply (B.chart (ρ.F.map f.op e)).injective
  rw [← B.changeFrame (ρ.F.map f.op e) (i : D), MulEquiv.apply_symm_apply, MulEquiv.apply_symm_apply]

/-- The local inclusion in a frame tests membership in the original range
on the same scheme viewed over the base. -/
private theorem mem_chart_range_iff (j : H ⟶ Y) {T : Scheme.{u}} {g : T ⟶ X}
    (e : ρ.F.obj (op (Over.mk g)))
    {V : Over T} (x : V ⟶ ((GroupScheme.baseChange g).obj B.bundle).X) :
    x ∈ (SubgroupFunctor.range
      ((GroupScheme.baseChange g).map j ≫ (B.chartIso e).hom)).carrier V ↔
    (B.chart (T := (Over.map g).obj V) (TwistedSpace.frameOver ρ e V)).symm
      (baseChangePointsEquiv g B.bundle V x) ∈
        (SubgroupFunctor.range j).carrier ((Over.map g).obj V) := by
  let e' : ρ.F.obj (op ((Over.map g).obj V)) := TwistedSpace.frameOver ρ e V
  have h (z : V ⟶ ((GroupScheme.baseChange g).obj Y).X) :
      baseChangePointsEquiv g B.bundle V (z ≫ (B.chartIso e).hom.hom.hom) =
        B.chart e' (baseChangePointsEquiv g Y V z) := by
    exact (congrArg (baseChangePointsEquiv g B.bundle V) (B.chartIso_apply e z)).trans
      ((baseChangePointsEquiv g B.bundle V).apply_symm_apply _)
  rw [SubgroupFunctor.mem_range, SubgroupFunctor.mem_range]
  constructor
  · rintro ⟨y, rfl⟩
    refine ⟨baseChangePointsEquiv g H V y, ?_⟩
    rw [Grp.comp_hom_hom, ← Category.assoc, h, MulEquiv.symm_apply_apply,
      baseChangePointsEquiv_comp]
  · rintro ⟨y, hy⟩
    refine ⟨(baseChangePointsEquiv g H V).symm y, ?_⟩
    apply (baseChangePointsEquiv g B.bundle V).injective
    rw [Grp.comp_hom_hom, ← Category.assoc, h, baseChangePointsEquiv_comp,
      MulEquiv.apply_symm_apply, hy, MulEquiv.apply_symm_apply]

private theorem matching (j : H ⟶ Y) [Mono j.hom.hom]
    (hj : ∀ d, SubgroupFunctor.range (j ≫ (a d).asIso.hom) = SubgroupFunctor.range j)
    (𝒰 : Scheme.Cover.{u} (Scheme.precoverage @Etale) X)
    (e : ∀ i : 𝒰.I₀, ρ.F.obj (op (Over.mk (𝒰.f i)))) :
    SubgroupFunctor.IsMatchingEtale (G := B.bundle) 𝒰 fun i =>
      SubgroupFunctor.range ((GroupScheme.baseChange (𝒰.f i)).map j ≫ (B.chartIso (e i)).hom) := by
  intro i k V W b x hx
  have hx' := (B.mem_chart_range_iff j (e k) x).mp hx
  apply (B.mem_chart_range_iff j (e i) _).mpr
  rw [MulEquiv.apply_symm_apply]
  apply B.changeFrame_mem j hj _ (ρ.F.map b.op (TwistedSpace.frameOver ρ (e k) W))
  rw [B.symm_naturality]
  exact (SubgroupFunctor.range j).comp_mem b hx'

/-- A closed relative Borel invariant under the action gives a relative Borel
in every twist of the reductive group. -/
theorem isRelativeQuasiSplit_of_invariant (hY : IsReductive Y) (j : H ⟶ Y)
    (hB : IsRelativeBorelSubgroup j) (hc : IsClosedSubgroup j)
    (hj : ∀ d, SubgroupFunctor.range (j ≫ (a d).asIso.hom) = SubgroupFunctor.range j) :
    IsRelativeQuasiSplit B.bundle := by
  have hG := B.isReductive hY
  have : IsAffineHom B.bundle.X.hom := hG.isAffineHom
  have : Mono j.hom.hom := hB.isRelativeParabolicSubgroup.mono
  obtain ⟨𝒰, h𝒰⟩ := ρ.locally_nonempty
  let e := fun i => (h𝒰 i).some
  let l := fun i => (GroupScheme.baseChange (𝒰.f i)).map j ≫ (B.chartIso (e i)).hom
  have hl (i) : IsRelativeBorelSubgroup (l i) :=
    (hB.baseChange hY (𝒰.f i)).comp_iso (B.chartIso (e i))
  let F := fun i => SubgroupFunctor.range (l i)
  have hm : SubgroupFunctor.IsMatchingEtale (G := B.bundle) 𝒰 F := B.matching j hj 𝒰 e
  have hr (i) : (F i).IsClosedRepresentable :=
    ⟨_, l i, ⟨(hl i).isRelativeParabolicSubgroup.mono, rfl⟩,
      (hc.baseChange (𝒰.f i)).comp_iso (B.chartIso (e i))⟩
  obtain ⟨C, c, hrep, hcl⟩ :=
    SubgroupFunctor.isClosedRepresentable_etaleDescentSubgroup 𝒰 F hm hr
  refine ⟨hG, C, c, IsRelativeBorelSubgroup.of_etale_cover 𝒰 hcl (fun i => ?_)⟩
  apply (hl i).of_range_eq (hrep.baseChange (𝒰.f i)).1
  rw [(hrep.baseChange (𝒰.f i)).2, SubgroupFunctor.baseChange_etaleDescentSubgroup 𝒰 F hm i]

end TwistedGroup

/-- Twisting by based automorphisms preserves relative quasi-splitness. -/
theorem pinnedForm : PinnedFormStatement.{u} := by
  intro k _ X D f ρ B
  let p := splitPinning D k
  have hG := p.isConnectedReductive.isReductive
  have hB := p.isGeometricBorelSubgroup_negativeBorelHom
  apply B.isRelativeQuasiSplit_of_invariant (hG.baseChange f)
    ((GroupScheme.baseChange f).map p.negativeBorelHom)
    ((hB.isRelativeBorelSubgroup p.isConnectedReductive).baseChange hG f)
    (hB.1.isClosedSubgroup.baseChange f)
  intro d
  exact (p.isoOfBasedRootDatumAut (splitOuterEquiv D k d)).range_baseChange_negativeBorelHom_comp f

end Langlands.Ngo
