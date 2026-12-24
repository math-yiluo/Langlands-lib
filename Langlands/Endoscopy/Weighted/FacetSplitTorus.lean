import Langlands.Endoscopy.Weighted.FacetHyperspecial
import Langlands.GroupScheme.Reductive.GaloisPinningMaximalSplit

/-! # A maximal split torus in the apartment of a chart with trivial conjugator -/

noncomputable section
namespace Langlands.Endoscopy.Weighted.Facet

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Ngo Nonstandard
open scoped CategoryTheory.MonObj GeometricLie

universe i x y r u g
set_option backward.isDefEq.respectTransparency false

/-- Geometric points of a base change, pushed along a base-changed homomorphism, correspond to
the original geometric points pushed along the homomorphism. -/
private theorem affineBaseChangeEquiv_comp {k' K' : Type u} [Field k'] [Field K'] [Algebra k' K']
    {G H : GroupScheme (Spec (CommRingCat.of k'))} (f : G ⟶ H)
    (x : Lie.AffinePoints ((GroupScheme.baseChange (algebraBaseMap k' K')).obj G) K') :
    Lie.affineBaseChangeEquiv k' K' H K'
      (x ≫ ((GroupScheme.baseChange (algebraBaseMap k' K')).map f).hom.hom) =
      Lie.affineBaseChangeEquiv k' K' G K' x ≫ f.hom.hom := by
  change (Lie.affineBaseTestIso k' K' K').inv ≫
      baseChangePointsEquiv (algebraBaseMap k' K') H _
        (x ≫ ((GroupScheme.baseChange (algebraBaseMap k' K')).map f).hom.hom) =
    ((Lie.affineBaseTestIso k' K' K').inv ≫
      baseChangePointsEquiv (algebraBaseMap k' K') G _ x) ≫ f.hom.hom
  rw [baseChangePointsEquiv_comp, Category.assoc]

variable {D : BasedDatum.{i,x,y}} {R : Set D.I} {k : Type r} [Field k] [Finite k]
  {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {A : FieldFrame k F} {B : TameFrame A} {P : TameGrading B}
  {S : Set D.I} {Γ : Type g} [Group Γ] [Finite Γ] {π : UnramifiedQuotient F Γ}
  {ρ : Γ →* D.datum.Aut}

local notation "K" => SeparableClosure F

namespace Chart

/-- Let the chart conjugator be trivial and let the ordinary Galois action preserve the chosen
base. Then the largest split subtorus of the pinned torus is a maximal split torus of the group,
its torus centralizer lies in the pinned torus, and its geometric points lie in the chart
apartment. -/
theorem exists_largestSplitSubtorus_maximal (C : Chart R P) (hg : C.g = 1)
    (hd : ∀ σ : K ≃ₐ[F] K, C.p.galoisAction σ ∈ C.p.toSplitPinning.basedRootDatumAut) :
    ∃ (T : CommGroupScheme (Spec (CommRingCat.of F))) (_ : IsAffineHom T.toGrp.X.hom)
      (j : T.toGrp ⟶ C.p.torus.toGrp),
      IsLargestSplitSubtorus j ∧ IsMaximalSplitTorus (j ≫ C.p.inclusion) ∧
      torusCentralizer (j ≫ C.p.inclusion) ≤ SubgroupFunctor.range C.p.inclusion ∧
      ∀ s : GeometricLie.Points K T.toGrp, ∃ b, s ≫ (j ≫ C.p.inclusion).hom.hom = C.point b := by
  have : IsAffine C.p.torus.X.left := C.p.isAffine_torus
  have : LocallyOfFiniteType C.p.torus.toGrp.X.hom := C.p.locallyOfFiniteType_torus
  obtain ⟨T, j, hj⟩ := exists_largestSplitSubtorus C.p.torus
  have : IsAffineHom T.toGrp.X.hom := hj.1.1.isAffineHom
  refine ⟨T, inferInstance, j, hj, C.p.isMaximalSplitTorus_comp hd hj,
    C.p.torusCentralizer_le_range hd hj, fun s => ?_⟩
  refine ⟨(Lie.affineBaseChangeEquiv F K C.p.torus.toGrp K).symm (s ≫ j.hom.hom), ?_⟩
  rw [point, hg, one_mul, inv_one, mul_one]
  change _ = Lie.affineBaseChangeEquiv F K C.G K
    ((Lie.affineBaseChangeEquiv F K C.p.torus.toGrp K).symm (s ≫ j.hom.hom) ≫
      ((GroupScheme.baseChange (algebraBaseMap F K)).map C.p.inclusion).hom.hom)
  rw [affineBaseChangeEquiv_comp, MulEquiv.apply_symm_apply, Grp.comp_hom_hom, Category.assoc]

end Chart

/-- For a test pinning, the chart of every expansion at the origin has a maximal split torus
inside the pinned torus: the largest split subtorus of the pinned torus. Its torus centralizer
lies in the pinned torus and its geometric points lie in the chart apartment. -/
theorem TestPinning.exists_largestSplitSubtorus_maximal {C : LocalLevi π ρ S} (a : TestPinning C)
    {w : Words (Set.univ : Set D.I)} (e : (a.data P).Expansion w) :
    ∃ (T : CommGroupScheme (Spec (CommRingCat.of F))) (_ : IsAffineHom T.toGrp.X.hom)
      (j : T.toGrp ⟶ a.p.torus.toGrp),
      IsLargestSplitSubtorus j ∧ IsMaximalSplitTorus (j ≫ a.p.inclusion) ∧
      torusCentralizer (j ≫ a.p.inclusion) ≤ SubgroupFunctor.range a.p.inclusion ∧
      ∀ s : GeometricLie.Points K T.toGrp, ∃ b,
        s ≫ (j ≫ a.p.inclusion).hom.hom = e.chart.point b :=
  e.chart.exists_largestSplitSubtorus_maximal rfl (fun σ => (a.compatible.pinned σ).based)

/-- The torus map of a test pinning carries the torus of the original pinning onto the torus of
the test pinning compatibly with the two inclusions over the separable closure. -/
theorem TestPinning.originalTorus_comp_inclusion {C : LocalLevi π ρ S} (a : TestPinning C) :
    CommGroupScheme.groupHom
        ((CommGroupScheme.baseChange (algebraBaseMap F K)).map C.torus.inv ≫ a.torus) ≫
      a.p.toSplitPinning.inclusion = C.Q.toSplitPinning.inclusion := by
  have hQ : CommGroupScheme.groupHom C.torus.inv ≫ C.P.inclusion ≫ C.i = C.Q.inclusion := by
    rw [C.commutes]
    change CommGroupScheme.groupHom (C.torus.inv ≫ C.torus.hom) ≫ C.Q.inclusion = _
    rw [Iso.inv_hom_id]
    exact Category.id_comp _
  have h2 : CommGroupScheme.groupHom ((CommGroupScheme.baseChange (algebraBaseMap F K)).map
      C.torus.inv) ≫ C.P.toSplitPinning.inclusion ≫
        (GroupScheme.baseChange (algebraBaseMap F K)).map C.i = C.Q.toSplitPinning.inclusion := by
    change _ = (GroupScheme.baseChange (algebraBaseMap F K)).map C.Q.inclusion
    rw [← hQ, Functor.map_comp, Functor.map_comp]
    rfl
  rw [a.commutes] at h2
  exact h2

/-- For a test pinning, the largest split subtorus of the torus of the original pinning `C.Q`
is a maximal split torus of the group, and its geometric points lie in the apartment of the chart
of every expansion at the origin. -/
theorem TestPinning.exists_originalSplitTorus {C : LocalLevi π ρ S} (a : TestPinning C)
    {w : Words (Set.univ : Set D.I)} (e : (a.data P).Expansion w) :
    ∃ (T : CommGroupScheme (Spec (CommRingCat.of F))) (_ : IsAffineHom T.toGrp.X.hom)
      (j : T.toGrp ⟶ C.Q.torus.toGrp),
      IsLargestSplitSubtorus j ∧ IsMaximalSplitTorus (j ≫ C.Q.inclusion) ∧
      ∀ s : GeometricLie.Points K T.toGrp, ∃ b,
        s ≫ (j ≫ C.Q.inclusion).hom.hom = e.chart.point b := by
  have : IsAffine C.Q.torus.X.left := C.Q.isAffine_torus
  have : LocallyOfFiniteType C.Q.torus.toGrp.X.hom := C.Q.locallyOfFiniteType_torus
  obtain ⟨T, j, hj⟩ := exists_largestSplitSubtorus C.Q.torus
  have : IsAffineHom T.toGrp.X.hom := hj.1.1.isAffineHom
  refine ⟨T, inferInstance, j, hj,
    C.Q.isMaximalSplitTorus_comp (fun σ => (C.ambient.pinned σ).based) hj, fun s => ?_⟩
  let τ := CommGroupScheme.groupHom
    ((CommGroupScheme.baseChange (algebraBaseMap F K)).map C.torus.inv ≫ a.torus)
  refine ⟨(Lie.affineBaseChangeEquiv F K C.Q.torus.toGrp K).symm (s ≫ j.hom.hom) ≫
    τ.hom.hom, ?_⟩
  rw [Chart.point, show e.chart.g = 1 from rfl, one_mul, inv_one, mul_one]
  change _ = Lie.affineBaseChangeEquiv F K C.G K
    (((Lie.affineBaseChangeEquiv F K C.Q.torus.toGrp K).symm (s ≫ j.hom.hom) ≫ τ.hom.hom) ≫
      a.p.toSplitPinning.inclusion.hom.hom)
  rw [Category.assoc, ← Grp.comp_hom_hom, a.originalTorus_comp_inclusion]
  change _ = Lie.affineBaseChangeEquiv F K C.G K
    ((Lie.affineBaseChangeEquiv F K C.Q.torus.toGrp K).symm (s ≫ j.hom.hom) ≫
      ((GroupScheme.baseChange (algebraBaseMap F K)).map C.Q.inclusion).hom.hom)
  rw [affineBaseChangeEquiv_comp, MulEquiv.apply_symm_apply, Grp.comp_hom_hom, Category.assoc]

end Langlands.Endoscopy.Weighted.Facet
