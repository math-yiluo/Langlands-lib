import Langlands.CategoryTheory.GroupoidCycle
import Langlands.CategoryTheory.GroupoidCardinality.Basic
import Mathlib.Algebra.BigOperators.Fin

/-! # Cyclic descent of fixed objects and their weights -/

open CategoryTheory CategoryTheory.Endofunctor

namespace Langlands.GroupoidCardinality

universe u v w

namespace Cycle

variable {d : ℕ} {C : Fin (d + 1) → Type u} [∀ i, Category.{v} (C i)]
  (F : ∀ i : Fin d, C i.castSucc ⥤ C i.succ) (T : C (Fin.last d) ⥤ C 0)

/-- Extend a commuting square by applying a functor and adjoining a second square. -/
private theorem extend_square {A B : Type u} [Category.{v} A] [Category.{v} B] (G : A ⥤ B)
    {a a' b b' : A} {c c' : B} {f : a ⟶ a'} {g : b ⟶ b'} {h : c ⟶ c'}
    {p : a ⟶ b} {p' : a' ⟶ b'} {q : G.obj b ⟶ c} {q' : G.obj b' ⟶ c'}
    (hp : f ≫ p' = p ≫ g) (hq : G.map g ≫ q' = q ≫ h) :
    G.map f ≫ G.map p' ≫ q' = (G.map p ≫ q) ≫ h := by
  rw [← Functor.map_comp_assoc, hp, Functor.map_comp, Category.assoc, hq, Category.assoc]

/-- Each component of a fixed morphism intertwines the partial structure arrows. -/
theorem partialArrow_naturality {x y : IsoAlgebra (shift F T)} (f : x ⟶ y) (i : Fin (d + 1)) :
    (path F i).map (f.hom.f 0) ≫ partialArrow F T y i = partialArrow F T x i ≫ f.hom.f i := by
  induction i using Fin.induction with
  | zero => exact (Category.comp_id _).trans (Category.id_comp _).symm
  | succ i ih => exact extend_square (F i) ih (congrFun f.hom.h i.succ)

/-- The component at zero intertwines the two comparisons around the whole cycle. -/
theorem round_naturality {x y : IsoAlgebra (shift F T)} (f : x ⟶ y) :
    (loop F T).map (f.hom.f 0) ≫ round F T y = round F T x ≫ f.hom.f 0 :=
  extend_square T (partialArrow_naturality F T f (Fin.last d)) (congrFun f.hom.h 0)

section Equivalence

variable [∀ i, IsGroupoid (C i)]

/-- Evaluate at zero with the composite comparison around the cycle. -/
noncomputable def toLoop : IsoAlgebra (shift F T) ⥤ IsoAlgebra (loop F T) where
  obj x := IsoAlgebra.mk _ (asIso (round F T x))
  map f := ObjectProperty.homMk ⟨f.hom.f 0, round_naturality F T f⟩
  map_id _ := rfl
  map_comp _ _ := rfl

/-- Path images with the given return comparison at zero and identities elsewhere. -/
private def pathStructure (y : IsoAlgebra (loop F T)) :
    (shift F T).obj (fun i => (path F i).obj y.carrier) ⟶ (fun i => (path F i).obj y.carrier) :=
  fun i => Fin.cases (motive := fun j =>
    (shift F T).obj (fun k => (path F k).obj y.carrier) j ⟶ (path F j).obj y.carrier)
    y.obj.str (fun _ => 𝟙 _) i

/-- Extend along the first `d` edges of the cycle. -/
noncomputable def fromLoop : IsoAlgebra (loop F T) ⥤ IsoAlgebra (shift F T) where
  obj y := ⟨⟨fun i => (path F i).obj y.carrier, pathStructure F T y⟩,
    (isIso_pi_iff (pathStructure F T y)).2 fun _ => by infer_instance⟩
  map {y z} f := ObjectProperty.homMk
    { f := fun i => (path F i).map f.hom.f
      h := by
        funext i
        cases i using Fin.cases with
        | zero => exact f.hom.h
        | succ i =>
          change (path F i.succ).map f.hom.f ≫ 𝟙 _ = 𝟙 _ ≫ (path F i.succ).map f.hom.f
          rw [Category.comp_id, Category.id_comp] }
  map_id y := ObjectProperty.hom_ext _ (Endofunctor.Algebra.Hom.ext
    (funext fun i => (path F i).map_id y.carrier))
  map_comp f g := ObjectProperty.hom_ext _ (Endofunctor.Algebra.Hom.ext
    (funext fun i => (path F i).map_comp f.hom.f g.hom.f))

private theorem partialArrow_fromLoop (y : IsoAlgebra (loop F T)) (i : Fin (d + 1)) :
    partialArrow F T ((fromLoop F T).obj y) i = 𝟙 ((path F i).obj y.carrier) := by
  induction i using Fin.induction with
  | zero => rfl
  | succ i ih =>
    change (F i).map (partialArrow F T ((fromLoop F T).obj y) i.castSucc) ≫ 𝟙 _ = 𝟙 _
    exact (Category.comp_id _).trans (((F i).congr_map ih).trans ((F i).map_id _))

private noncomputable def pathIso (x : IsoAlgebra (shift F T)) :
    (fromLoop F T).obj ((toLoop F T).obj x) ≅ x := by
  let p : ((fromLoop F T).obj ((toLoop F T).obj x)).carrier ⟶ x.carrier := partialArrow F T x
  haveI : IsIso p := (isIso_pi_iff p).2 fun _ => by infer_instance
  refine ObjectProperty.isoMk _ (Endofunctor.Algebra.isoMk (asIso p) ?_)
  funext i
  cases i using Fin.cases with
  | zero => exact (Category.comp_id (round F T x)).symm
  | succ i => exact (Category.id_comp (partialArrow F T x i.succ)).symm

private noncomputable def returnIso (y : IsoAlgebra (loop F T)) :
    (toLoop F T).obj ((fromLoop F T).obj y) ≅ y := by
  refine ObjectProperty.isoMk _ (Endofunctor.Algebra.isoMk (Iso.refl y.carrier) ?_)
  change (loop F T).map (𝟙 y.carrier) ≫ y.obj.str = round F T ((fromLoop F T).obj y) ≫ 𝟙 _
  erw [(loop F T).map_id, Category.id_comp, Category.comp_id, round, partialArrow_fromLoop,
    T.map_id, Category.id_comp]
  rfl

/-- The fixed groupoid of the shift is equivalent to the fixed groupoid of one turn. -/
noncomputable def equivalence : IsoAlgebra (shift F T) ≌ IsoAlgebra (loop F T) :=
  CategoryTheory.Equivalence.mk (toLoop F T) (fromLoop F T)
    (Iso.symm (NatIso.ofComponents (pathIso F T) (fun f => ObjectProperty.hom_ext _
      (Endofunctor.Algebra.Hom.ext (funext (partialArrow_naturality F T f))))))
    (NatIso.ofComponents (returnIso F T) (fun f => ObjectProperty.hom_ext _
      (Endofunctor.Algebra.Hom.ext ((Category.comp_id f.hom.f).trans
        (Category.id_comp f.hom.f).symm))))

end Equivalence

section Weights

variable {K : Type w} [Field K] (w : ∀ i, C i ⥤ SingleObj Kˣ)
  (hF : ∀ (i : Fin d) {a b : C i.castSucc} (f : a ⟶ b),
    (w i.succ).map ((F i).map f) = (w i.castSucc).map f)
  (hT : ∀ {a b : C (Fin.last d)} (f : a ⟶ b), (w 0).map (T.map f) = (w (Fin.last d)).map f)

include hF in
/-- Transport along a path preserves the weight of an arrow at zero. -/
theorem map_path {a b : C 0} (f : a ⟶ b) (i : Fin (d + 1)) :
    (w i).map ((path F i).map f) = (w 0).map f := by
  induction i using Fin.induction with
  | zero => rfl
  | succ i ih => exact (hF i ((path F i.castSucc).map f)).trans ih

/-- The value of the zeroth functor on the structure arrow of a return object. -/
def returnWeight : Weight (IsoAlgebra (loop F T)) K where
  val y := ((w 0).map y.obj.str : Kˣ).val
  invariant {x y} f := by
    have hw : (w 0).map ((loop F T).map f.hom.f) = (w 0).map f.hom.f :=
      (hT ((path F (Fin.last d)).map f.hom.f)).trans (map_path F w hF f.hom.f (Fin.last d))
    have h := (w 0).congr_map f.hom.h
    rw [(w 0).map_comp, (w 0).map_comp, SingleObj.comp_as_mul, SingleObj.comp_as_mul,
      hw] at h
    have cancel (s t a : Kˣ) (e : t * a = a * s) : s.val = t.val :=
      congrArg Units.val (mul_left_cancel (e.symm.trans (mul_comm t a)))
    exact cancel _ _ ((w 0).map f.hom.f) h

private theorem telescope {M : Type*} [CommGroup M] (s b : Fin (d + 1) → M)
    (h0 : b 0 = 1) (hs : ∀ i : Fin d, b i.succ = s i.succ * b i.castSucc) :
    s 0 * b (Fin.last d) = ∏ i, s i := by
  have h : (∏ i : Fin d, b i.castSucc) * b (Fin.last d) =
      (∏ i : Fin d, s i.succ) * (∏ i : Fin d, b i.castSucc) := by
    rw [← Fin.prod_univ_castSucc, Fin.prod_univ_succ, h0, one_mul, ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun i _ => hs i
  rw [mul_comm] at h
  rw [Fin.prod_univ_succ, mul_right_cancel h]

include hF hT in
/-- The weight of the full comparison is the product of all structure weights. -/
theorem map_round (x : IsoAlgebra (shift F T)) :
    ((w 0).map (round F T x) : Kˣ) = ∏ i, ((w i).map (x.obj.str i) : Kˣ) := by
  let b : Fin (d + 1) → Kˣ := fun i => (w i).map (partialArrow F T x i)
  let s : Fin (d + 1) → Kˣ := fun i => (w i).map (x.obj.str i)
  have h0 : b 0 = 1 := (w 0).map_id (x.carrier 0)
  have hs (i : Fin d) : b i.succ = s i.succ * b i.castSucc := by
    exact ((w i.succ).map_comp ((F i).map (partialArrow F T x i.castSucc))
      (x.obj.str i.succ)).trans (congrArg (s i.succ * ·) (hF i (partialArrow F T x i.castSucc)))
  exact ((w 0).map_comp (T.map (partialArrow F T x (Fin.last d))) (x.obj.str 0)).trans
    ((congrArg (s 0 * ·) (hT (partialArrow F T x (Fin.last d)))).trans (telescope s b h0 hs))

end Weights

end Cycle

open Langlands.GroupoidCardinality.Cycle

/-- Descent around a cycle, including the compatible weights and weighted cardinalities. -/
theorem cycle : CycleStatement.{u, v, w} := by
  intro d C _ _ F T
  refine ⟨Cycle.equivalence F T, Iso.refl _, ?_, ?_⟩
  · intro x
    change round F T x ≫ 𝟙 _ = (loop F T).map (𝟙 _) ≫ round F T x
    rw [(loop F T).map_id, Category.id_comp, Category.comp_id]
  intro K _ _ w hF hT
  let a := returnWeight F T w hF hT
  refine ⟨a, fun _ => rfl, ?_, ?_⟩
  · intro x
    exact (congrArg Units.val (map_round F T w hF hT x)).trans (Units.coe_prod _ _)
  · intro h
    exact ⟨h.of_equivalence (Cycle.equivalence F T), weightedCard_pullback _ h a⟩

end Langlands.GroupoidCardinality
