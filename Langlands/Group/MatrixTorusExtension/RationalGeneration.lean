import Langlands.GroupScheme.GeneratedFamily
import Langlands.GroupScheme.SplitExistence.RationalProducts
import Langlands.GroupScheme.Torus.WeylGroupSchemeQuotientPoints
import Langlands.GroupScheme.RelativeIdentityComponent.OpenGeometry
import Langlands.AlgebraicGeometry.SmoothReducedProof

/-! # Connected algebraic subgroups inside an abstract subgroup of rational points -/

noncomputable section
universe u
open CategoryTheory AlgebraicGeometry
open CategoryTheory.MonoidalCategory CategoryTheory.CartesianMonoidalCategory
open scoped CategoryTheory.MonObj
open Langlands.GroupScheme

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 750000

namespace Langlands.Group.MatrixTorusExtension

variable {k : Type u} [Field k] [IsAlgClosed k]
variable {G : GroupScheme (Spec (CommRingCat.of k))}

/-- Every rational point is a product of two points from a dominant family. -/
theorem two_factors [Smooth G.X.hom] [IsAffineHom G.X.hom] [ConnectedSpace G.X.left]
    {V : Over (Spec (CommRingCat.of k))} [IsAffineHom V.hom] [LocallyOfFiniteType V.hom]
    (p : V ⟶ G.X) (hp : IsDominant p.left) (g : rationalPoints G) :
    ∃ a b : Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ V, g = (a ≫ p) * (b ≫ p) := by
  have : IsAffine G.X.left := isAffine_of_isAffineHom G.X.hom
  have : IsAffine V.left := isAffine_of_isAffineHom V.hom
  have : IsReduced G.X.left :=
    Langlands.AlgebraicGeometry.SmoothReducedProof.isReduced_of_smooth_over_field k _ G.X.hom
  have : IsLocallyNoetherian G.X.left := LocallyOfFiniteType.isLocallyNoetherian G.X.hom
  have : IrreducibleSpace G.X.left :=
    Langlands.AlgebraicGeometry.irreducibleSpace_of_smooth_connected G.X.hom
  have : LocallyOfFiniteType p.left := by
    have : LocallyOfFiniteType (p.left ≫ G.X.hom) := by rw [Over.w]; infer_instance
    exact locallyOfFiniteType_of_comp p.left G.X.hom
  obtain ⟨O,hO,hne,hsub⟩ := SplitExistence.exists_open_subset_range p.left
    (g.left (IsLocalRing.closedPoint k))
  obtain ⟨x,y,h, hx, hy⟩ := SplitExistence.exists_mul_mem_open hO hne g
  obtain ⟨a,ha⟩ := HomogeneousClosedImmersion.exists_rational_lift p x (hsub hx)
  obtain ⟨b,hb⟩ := HomogeneousClosedImmersion.exists_rational_lift p y (hsub hy)
  exact ⟨a,b,by rw [ha,hb]; exact h⟩

open ImageGeneration in
/-- A dominant power gives pointwise generation, even inside an abstract subgroup. -/
theorem generated_points {V : Over (Spec (CommRingCat.of k))} (hV : FinitePowerGood (Spec (CommRingCat.of k)) V) {f : V ⟶ G.X}
    (D : GeneratedImage f) (hD : D.HasSmoothConnectedGeneration) (S : Subgroup (rationalPoints G))
    (hS : ∀ v : Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ V, v ≫ f ∈ S) : (rationalPoints.map D.inclusion).range ≤ S := by
  obtain ⟨hs,ha,hc,n,_,hd⟩ := hD
  have : ConnectedSpace D.group.X.left :=
    GeometricallyConnected.connectedSpace_of_subsingleton (f := D.group.X.hom)
  have hP := finitePowerGood_finitePower V hV n
  have := hP.1
  have := hP.2.1
  have hword (a : Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ finitePower V n) :
      rationalPoints.map D.inclusion (a ≫ D.powerMap n) ∈ S := by
    change (a ≫ D.powerMap n) ≫ D.inclusion.hom.hom ∈ S
    rw [D.powerMap_comp_points, orderedPowerMap_points]
    apply S.list_prod_mem
    intro x hx
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hx
    exact hS _
  rintro _ ⟨g,rfl⟩
  obtain ⟨a,b,rfl⟩ := two_factors (G := D.group) (D.powerMap n) hd g
  rw [map_mul]
  exact S.mul_mem (hword a) (hword b)

variable [Smooth G.X.hom] [IsAffineHom G.X.hom]

omit [IsAlgClosed k] in
/-- Inside an abstract subgroup of rational points there is a smooth connected
closed subgroup of largest Lie dimension. -/
theorem max_dimension (S : Subgroup (rationalPoints G)) :
    ∃ (H : GroupScheme (Spec (CommRingCat.of k))) (i : H ⟶ G) (_ : Smooth H.X.hom) (hAff : IsAffineHom H.X.hom)
      (_ : ConnectedSpace H.X.left), IsClosedSubgroup i ∧ (rationalPoints.map i).range ≤ S ∧
      ∀ (L : GroupScheme (Spec (CommRingCat.of k))) (j : L ⟶ G) [Smooth L.X.hom] [IsAffineHom L.X.hom]
        [ConnectedSpace L.X.left], IsClosedSubgroup j → (rationalPoints.map j).range ≤ S →
        Lie.dimension L ≤ @Lie.dimension k _ H hAff := by
  classical
  let P (n : ℕ) : Prop := ∃ (H : GroupScheme (Spec (CommRingCat.of k))) (i : H ⟶ G) (_ : Smooth H.X.hom)
    (hAff : IsAffineHom H.X.hom) (_ : ConnectedSpace H.X.left), IsClosedSubgroup i ∧
      (rationalPoints.map i).range ≤ S ∧ @Lie.dimension k _ H hAff = n
  have hbound : ∀ n, P n → n ≤ Lie.dimension G := by
    rintro n ⟨H,i,hs,ha,hc,hi,_,rfl⟩
    have : IsClosedImmersion i.hom.hom.left := hi
    have : Mono i.hom.hom := Over.mono_of_mono_left _
    exact LinearMap.finrank_le_finrank_of_injective (Lie.targetMapLinear_injective i k)
  let E := Grp.trivial (Over (Spec (CommRingCat.of k)))
  have : IsAffineHom E.X.hom := inferInstanceAs (IsAffineHom (𝟙 (Spec (CommRingCat.of k))))
  have hE : P (Lie.dimension E) := by
    refine ⟨E,kernelUnit G, inferInstanceAs (Smooth (𝟙 (Spec (CommRingCat.of k)))), inferInstance,
      inferInstanceAs (ConnectedSpace (Spec (CommRingCat.of k))), kernelUnit_isClosedSubgroup G, ?_, rfl⟩
    rintro _ ⟨x,rfl⟩
    have hx : x = 1 := toUnit_unique _ _
    rw [hx,map_one]
    exact S.one_mem
  obtain ⟨H,i,hs,ha,hc,hi,hS,he⟩ := Nat.findGreatest_spec (P := P) (hbound _ hE) hE
  refine ⟨H,i,hs,ha,hc,hi,hS,?_⟩
  intro L j hs' ha' hc' hj hjS
  rw [he]
  have hL : P (Lie.dimension L) := ⟨L,j,hs',ha',hc',hj,hjS,rfl⟩
  exact Nat.le_findGreatest (hbound _ hL) hL

/-- The largest connected algebraic part of an abstract point subgroup contains
the rational images of all smooth connected affine groups landing there. -/
theorem connected_part (S : Subgroup (rationalPoints G)) :
    ∃ (H : GroupScheme (Spec (CommRingCat.of k))) (i : H ⟶ G), Smooth H.X.hom ∧ IsAffineHom H.X.hom ∧
      ConnectedSpace H.X.left ∧ IsClosedSubgroup i ∧ (rationalPoints.map i).range ≤ S ∧
      ∀ (L : GroupScheme (Spec (CommRingCat.of k))) (j : L ⟶ G) [Smooth L.X.hom] [IsAffineHom L.X.hom]
        [ConnectedSpace L.X.left], (rationalPoints.map j).range ≤ S →
        (rationalPoints.map j).range ≤ (rationalPoints.map i).range := by
  obtain ⟨H,i,hs,ha,hc,hi,hS,hmax⟩ := max_dimension (G := G) S
  refine ⟨H,i,hs,ha,hc,hi,hS,?_⟩
  intro L j hs' ha' hc' hj
  have hg := smoothConnectedAffineGeometry.2 k H L hs ha hc hs' ha' hc'
  let f : H.X ⊗ L.X ⟶ G.X :=
    (fst H.X L.X ≫ i.hom.hom) * (snd H.X L.X ≫ j.hom.hom)
  let e : Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ H.X ⊗ L.X := lift 1 1
  have he : e ≫ f = 1 := by simp [e,f,MonObj.comp_mul,MonObj.one_comp]
  obtain ⟨D,hD⟩ := ImageGeneration.pointedImageGeneration k G inferInstance inferInstance _
    hg.1 hg.2.1 hg.2.2.2 e f he
  have := hD.1
  have := hD.2.1
  have := hD.2.2.1
  have : ConnectedSpace D.group.X.left :=
    GeometricallyConnected.connectedSpace_of_subsingleton (f := D.group.X.hom)
  have hDS : (rationalPoints.map D.inclusion).range ≤ S := by
    apply generated_points (ImageGeneration.finitePowerGood_of_geometricallyIntegral _
      hg.1 hg.2.1 hg.2.2.2) D hD
    intro v
    rw [show v ≫ f = ((v ≫ fst H.X L.X) ≫ i.hom.hom) * ((v ≫ snd H.X L.X) ≫ j.hom.hom) by
      simp only [f, MonObj.comp_mul, Category.assoc]]
    exact S.mul_mem (hS ⟨_,rfl⟩) (hj ⟨_,rfl⟩)
  have hle : SubgroupFunctor.range i ≤ SubgroupFunctor.range D.inclusion := by
    intro T x hx
    obtain ⟨a,rfl⟩ := SubgroupFunctor.mem_range.mp hx
    refine SubgroupFunctor.mem_range.mpr ⟨lift a 1 ≫ D.factor,?_⟩
    rw [D.factor_comp_points]
    simp [f,MonObj.comp_mul,MonObj.one_comp]
  have hr : (SubgroupFunctor.range D.inclusion).IsRepresentedBy D.inclusion :=
    ⟨D.represents.1,rfl⟩
  let q : H ⟶ D.group := hr.factorHom i hle
  have hq : q ≫ D.inclusion = i := hr.factorHom_comp i hle
  have hcl : IsClosedSubgroup q := IsClosedSubgroup.of_comp D.closed (by rw [hq]; exact hi)
  have : IsIso q := by
    by_contra hn
    exact (Lie.dimension_lt_of_proper_closedSubgroup q hcl hn).not_ge
      (hmax _ _ D.closed hDS)
  have hinv : inv q ≫ i = D.inclusion := by rw [← hq, IsIso.inv_hom_id_assoc]
  rintro _ ⟨x,rfl⟩
  refine ⟨(lift 1 x ≫ D.factor) ≫ (inv q).hom.hom,?_⟩
  change ((lift 1 x ≫ D.factor) ≫ (inv q).hom.hom) ≫ i.hom.hom = x ≫ j.hom.hom
  rw [Category.assoc, ← Grp.comp_hom_hom, hinv, D.factor_comp_points]
  simp [f,MonObj.comp_mul,MonObj.one_comp]

end Langlands.Group.MatrixTorusExtension
