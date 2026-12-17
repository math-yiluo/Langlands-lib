import Langlands.CategoryTheory.GroupoidPi
import Langlands.CategoryTheory.GroupoidCardinality.Basic

/-! # Products of weighted cardinalities and fixed objects -/

open CategoryTheory CategoryTheory.Endofunctor

namespace Langlands.GroupoidCardinality

universe t u v w

variable {I : Type t} {C : I → Type u} [∀ i, Category.{v} (C i)]

private theorem pi_classes (C : I → Type u) [∀ i, Category.{v} (C i)] :
    Function.Bijective fun s : ∀ i, Skeleton (C i) =>
      toSkeleton (fun i => (fromSkeleton (C i)).obj (s i)) := by
  constructor
  · intro s t h
    funext i
    simpa only [toSkeleton_fromSkeleton_obj] using
      congr_toSkeleton_of_iso (CategoryTheory.Pi.isoApp (Skeleton.isoOfEq h) i)
  · intro s
    let x := (fromSkeleton (∀ i, C i)).obj s
    refine ⟨fun i => toSkeleton (x i), ?_⟩
    exact (congr_toSkeleton_of_iso (CategoryTheory.Pi.isoMk fun i =>
      fromSkeletonToSkeletonIso (x i))).trans (toSkeleton_fromSkeleton_obj s)

/-- Finite groupoids are closed under finite dependent products. -/
theorem IsFinite.pi [Finite I] (h : ∀ i, IsFinite (C i)) : IsFinite (∀ i, C i) where
  groupoid := by
    refine ⟨fun {_ _} f => (isIso_pi_iff f).mpr fun i => ?_⟩
    let := (h i).groupoid
    infer_instance
  classes := by
    let _ (i : I) := (h i).classes
    exact Finite.of_surjective _ (pi_classes C).surjective
  automorphisms x := by
    let _ (i : I) := (h i).automorphisms (x i)
    exact inferInstanceAs (Finite (∀ i, x i ⟶ x i))

/-- The cardinality for the product weight is multiplicative over any field. -/
theorem weightedCard_pi [Fintype I] (h : ∀ i, IsFinite (C i)) {K : Type w} [Field K]
    (a : ∀ i, Weight (C i) K) :
    weightedCard (IsFinite.pi h) (Weight.pi a) = ∏ i, weightedCard (h i) (a i) := by
  classical
  let _ (i : I) := (h i).classes
  let _ (i : I) := Fintype.ofFinite (Skeleton (C i))
  rw [weightedCard_eq_sum (IsFinite.pi h) (Weight.pi a)
    (fun s : ∀ i, Skeleton (C i) => fun i => (fromSkeleton (C i)).obj (s i)) (pi_classes C)]
  unfold weightedCard
  rw [Fintype.prod_sum]
  refine Fintype.sum_congr _ _ fun s => ?_
  let x := fun i => (fromSkeleton (C i)).obj (s i)
  change (∏ i, (a i).val (x i)) / (Nat.card (∀ i, x i ⟶ x i) : K) = _
  rw [Nat.card_pi, Nat.cast_prod, Finset.prod_div_distrib]

/-- Coordinate projection is an equivalence for any family of endofunctors. -/
theorem fixedPi_isEquivalence (F : ∀ i, C i ⥤ C i) : (fixedPi F).IsEquivalence where
  faithful := by
    constructor
    intro X Y f g h
    refine ObjectProperty.hom_ext _ (Algebra.Hom.ext ?_)
    funext i
    exact congrArg (fun k => k.hom.f) (congrFun h i)
  full := by
    constructor
    intro X Y f
    refine ⟨ObjectProperty.homMk { f := fun i => (f i).hom.f, h := ?_ }, rfl⟩
    funext i
    let k : X.carrier i ⟶ Y.carrier i := (f i).hom.f
    have h : (F i).map k ≫ (𝟙 _ ≫ Y.obj.str i) = (𝟙 _ ≫ X.obj.str i) ≫ k :=
      (f i).hom.h
    erw [Category.id_comp, Category.id_comp] at h
    exact h
  essSurj := by
    apply Functor.essSurj_of_surj
    intro Y
    refine ⟨IsoAlgebra.mk (fun i => (Y i).carrier)
      (CategoryTheory.Pi.isoMk fun i => (Y i).str), ?_⟩
    funext i
    apply ObjectProperty.FullSubcategory.ext
    change (⟨(Y i).carrier, 𝟙 _ ≫ (Y i).obj.str⟩ : Endofunctor.Algebra (F i)) = (Y i).obj
    rw [Category.id_comp]

/-- Weighted cardinality and fixed objects for finite dependent products. -/
theorem piStatement : PiStatement.{t,u,v,w} := by
  intro I _ C _
  exact ⟨fun h => ⟨IsFinite.pi h, fun _ _ a => weightedCard_pi h a⟩, fixedPi_isEquivalence⟩

end Langlands.GroupoidCardinality
