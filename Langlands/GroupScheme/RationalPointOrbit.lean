import Langlands.GroupScheme.RationalTranslationConstantComposition
import Langlands.GroupScheme.RationalMonoidClosure

/-! # The orbit map and stabilizer of a rational point -/

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open CategoryTheory.MonoidalCategory CategoryTheory.CartesianMonoidalCategory
open scoped CategoryTheory.MonObj

namespace Langlands.GroupScheme.GroupTranslationChart

set_option backward.isDefEq.respectTransparency false

variable {k : Type u} [Field k]
  {G : GroupScheme (Spec (CommRingCat.of k))} [Smooth G.X.hom] [ConnectedSpace G.X.left]
  {X : Over (Spec (CommRingCat.of k))} [IsIntegral X.left] [X.left.IsSeparated]
  (B : GroupTranslationChart G X)

local notation "K₀" => Over.mk (𝟙 (Spec (CommRingCat.of k)))

variable (G) in
/-- Pair a varying group element with the specified rational point. -/
def pointOrbitPair (x : K₀ ⟶ X) : G.X ⟶ G.X ⊗ X :=
  lift (𝟙 G.X) (toUnit G.X ≫ x)

/-- The open subspace of the group where translation of the point is defined. -/
def pointOrbitDomain (x : K₀ ⟶ X) : Over (Spec (CommRingCat.of k)) :=
  pullback (pointOrbitPair G x) (B.domainInclusion B)

/-- The inclusion of the orbit domain into the group. -/
def pointOrbitInclusion (x : K₀ ⟶ X) : B.pointOrbitDomain x ⟶ G.X :=
  pullback.fst _ _

/-- The lift from the orbit domain to the maximal translation domain. -/
def pointOrbitLift (x : K₀ ⟶ X) : B.pointOrbitDomain x ⟶ B.domainOver B :=
  pullback.snd _ _

theorem pointOrbitLift_fac (x : K₀ ⟶ X) :
    B.pointOrbitLift x ≫ B.domainInclusion B =
      B.pointOrbitInclusion x ≫ pointOrbitPair G x :=
  pullback.condition.symm

instance (x : K₀ ⟶ X) : IsOpenImmersion (B.pointOrbitInclusion x).left :=
  MorphismProperty.of_isPullback
    (((IsPullback.of_hasPullback (pointOrbitPair G x) (B.domainInclusion B)).map
      (Over.forget _)).flip)
    (inferInstance : IsOpenImmersion (B.domainInclusion B).left)

instance (x : K₀ ⟶ X) : LocallyOfFiniteType (B.pointOrbitDomain x).hom := by
  rw [← Over.w (B.pointOrbitInclusion x)]
  infer_instance

/-- The actual orbit morphism on the open domain. -/
def pointOrbitMap (x : K₀ ⟶ X) : B.pointOrbitDomain x ⟶ X :=
  B.pointOrbitLift x ≫ B.actionHom B

/-- A rational point of the group is a stabilizer point if its translation
is defined at the specified point and fixes it. -/
def FixesAt (x : K₀ ⟶ X) (g : K₀ ⟶ G.X) : Prop :=
  ∃ w : K₀ ⟶ B.domainOver B, w ≫ B.domainInclusion B = lift g x ∧
    w ≫ B.actionHom B = x

theorem fixesAt_iff_pointOrbit (x : K₀ ⟶ X) (g : K₀ ⟶ G.X) :
    B.FixesAt x g ↔
      ∃ t : K₀ ⟶ B.pointOrbitDomain x,
        t ≫ B.pointOrbitInclusion x = g ∧ t ≫ B.pointOrbitMap x = x := by
  have hunit : toUnit K₀ = 𝟙 K₀ := toUnit_unit
  have hg : g ≫ pointOrbitPair G x = lift g x := by
    simp only [pointOrbitPair, comp_lift, Category.comp_id, comp_toUnit_assoc,
      hunit, Category.id_comp]
  constructor
  · rintro ⟨w, hw, hx⟩
    let t := pullback.lift g w (hg.trans hw.symm)
    exact ⟨t, pullback.lift_fst _ _ _, by
      change t ≫ pullback.snd (pointOrbitPair G x) (B.domainInclusion B) ≫ B.actionHom B = x
      rw [pullback.lift_snd_assoc, hx]⟩
  · rintro ⟨t, ht, hx⟩
    refine ⟨t ≫ B.pointOrbitLift x, ?_, ?_⟩
    · rw [Category.assoc, pointOrbitLift_fac, ← Category.assoc, ht, hg]
    · exact (Category.assoc _ _ _).trans hx

/-- If translation by the unit is defined at the point, the rational
stabilizer points form a submonoid. -/
def pointStabilizerMonoid (x : K₀ ⟶ X) (he : B.FixesAt x 1) :
    Submonoid (K₀ ⟶ G.X) where
  carrier := {g | B.FixesAt x g}
  one_mem' := he
  mul_mem' := by
    intro g h hg hh
    obtain ⟨u, hu, hux⟩ := hh
    obtain ⟨v, hv, hvx⟩ := hg
    have : Nonempty (Over.mk (𝟙 (Spec (CommRingCat.of k)))).left := ⟨IsLocalRing.closedPoint k⟩
    have hunit : toUnit K₀ = 𝟙 K₀ := toUnit_unit
    obtain ⟨w, hw, hwa⟩ := action_mul_const B g h x u v
      (by rw [hunit, Category.id_comp]; exact hu)
      (by rw [hux]; exact hv)
    refine ⟨w, ?_, hwa.trans hvx⟩
    simpa only [hunit, Category.id_comp] using hw

set_option maxHeartbeats 2500000 in
/-- On the orbit domain the closure of the stabilizing rational points
is exactly the fibre of the orbit map over the specified point. -/
theorem stabilizerClosure_preimage [IsAlgClosed k] [LocallyOfFiniteType X.hom]
    (x : K₀ ⟶ X) (he : B.FixesAt x 1) :
    (B.pointOrbitInclusion x).left ⁻¹'
        closure (rationalPointImage G (B.pointStabilizerMonoid x he : Set _)) =
      (B.pointOrbitMap x).left ⁻¹' {x.left (IsLocalRing.closedPoint k)} := by
  let U := B.pointOrbitDomain x
  let j := B.pointOrbitInclusion x
  let m := B.pointOrbitMap x
  let c := IsLocalRing.closedPoint k
  let S := rationalPointImage G (B.pointStabilizerMonoid x he : Set _)
  let C : Set U.left := m.left ⁻¹' {x.left c}
  have hx : IsClosed ({x.left c} : Set X.left) :=
    ((pointEquivClosedPoint X.hom) ⟨x.left, Over.w x⟩).property
  have hC : IsClosed C := hx.preimage m.left.continuous
  have hS : j.left ⁻¹' S ⊆ C := by
    rintro y ⟨g, hg, hgy⟩
    have hg' : B.FixesAt x g := hg
    obtain ⟨q, hq, hqa⟩ := (fixesAt_iff_pointOrbit B x g).mp hg'
    have hy : q.left c = y := by
      apply j.left.isOpenEmbedding.injective
      have h := congrArg (fun f : K₀ ⟶ G.X ↦ f.left c) hq
      exact h.trans hgy
    change m.left y = x.left c
    rw [← hy]
    exact congrArg (fun f : K₀ ⟶ X ↦ f.left c) hqa
  have : JacobsonSpace U.left := LocallyOfFiniteType.jacobsonSpace U.hom
  have hR : ∀ y ∈ C ∩ closedPoints U.left, j.left y ∈ S := by
    intro y hy
    let t := closedPointOver U y hy.2
    have ht : t.left c = y := closedPointOver_apply _ _ _
    have htm : t ≫ m = x := by
      apply Over.OverMorphism.ext
      apply ext_of_apply_closedPoint_eq X.hom (Over.w (t ≫ m)) (Over.w x)
      change m.left (t.left c) = x.left c
      rw [ht]
      exact hy.1
    have hfix := (fixesAt_iff_pointOrbit B x (t ≫ j)).mpr ⟨t, rfl, htm⟩
    refine ⟨t ≫ j, hfix, ?_⟩
    change j.left (t.left c) = j.left y
    rw [ht]
  change j.left ⁻¹' closure S = C
  apply Set.Subset.antisymm
  · rw [j.left.isOpenMap.preimage_closure_eq_closure_preimage j.left.continuous]
    exact closure_minimal hS hC
  · intro y hy
    have hy' : y ∈ closure (C ∩ closedPoints U.left) := by
      rwa [closure_inter_closedPoints hC]
    exact map_mem_closure j.left.continuous hy' hR

end Langlands.GroupScheme.GroupTranslationChart
