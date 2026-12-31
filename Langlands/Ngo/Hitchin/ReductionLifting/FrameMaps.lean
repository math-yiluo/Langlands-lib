import Langlands.Ngo.Hitchin.ReductionLifting.Frames

/-! # Equivariant maps defined by frames -/

noncomputable section
universe u
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped CategoryTheory.MonObj CategoryTheory.Obj
open Langlands.GroupScheme Langlands.GroupScheme.FppfTorsor
open Langlands.GroupScheme.FppfTorsor.Excision hiding base
open Langlands.AlgebraicGeometry.AlgebraicSpace (fppfTopology)

namespace Langlands.Ngo.Hitchin.ReductionLifting

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 800000

variable {S : Scheme.{u}} {U W V Z T : Over S} {J K : GroupScheme S}

/-- Equivariance over the original base, also for maps between torsors on different objects. -/
def Equivariance (i : J ⟶ K) (P : Fiber J W) (Q : Fiber K V) (f : total P ⟶ total Q) : Prop :=
  ∀ ⦃Z : Over S⦄ (g : Z ⟶ J.X) (p : Z ⟶ total P),
    act P g p ≫ f = act Q (g ≫ i.hom.hom) (p ≫ f)

namespace Cover
variable (a : U ⟶ W)

def splits (b : Z ⟶ W) : Sieve Z where
  arrows T t := ∃ u : T ⟶ U, u ≫ a = t ≫ b
  downward_closed := by
    rintro T V t ⟨u, hu⟩ f
    exact ⟨f ≫ u, by rw [Category.assoc, hu, Category.assoc]⟩

variable [Flat a.left] [LocallyOfFinitePresentation a.left] [Surjective a.left]

lemma splits_mem (b : Z ⟶ W) : splits a b ∈ fppfTopology S Z := by
  apply coverOfPoints
  intro x
  let T := Over.mk (pullback.fst b.left a.left ≫ Z.hom)
  let t : T ⟶ Z := Over.homMk (pullback.fst b.left a.left) rfl
  let u : T ⟶ U := Over.homMk (pullback.snd b.left a.left) (by
    change _ = pullback.fst b.left a.left ≫ Z.hom
    rw [← Over.w a, ← Over.w b, pullback.condition_assoc])
  have hs : Surjective (pullback.fst b.left a.left) := inferInstance
  exact ⟨T, t, ⟨u, Over.OverMorphism.ext pullback.condition.symm⟩,
    inferInstanceAs (Flat (pullback.fst b.left a.left)),
    inferInstanceAs (LocallyOfFinitePresentation (pullback.fst b.left a.left)), hs.1 x⟩

variable {P : Fiber J W} {Q : Fiber K V} {p : U ⟶ total P} {q : U ⟶ total Q}
  {i : J ⟶ K}

omit [Flat a.left] [LocallyOfFinitePresentation a.left] [Surjective a.left] in
lemma onFrame (hp : p ≫ π P = a) (z : Z ⟶ total P) (t : T ⟶ Z)
    (ht : splits a (z ≫ π P) t) :
    ∃ (u : T ⟶ U) (g : T ⟶ J.X), act P g (u ≫ p) = t ≫ z := by
  obtain ⟨u, hu⟩ := ht
  exact ⟨u, (transitive P (u ≫ p) (t ≫ z) (by rw [Category.assoc, hp, hu, Category.assoc])).exists⟩

lemma frame_ext (hp : p ≫ π P = a) {f f' : total P ⟶ total Q}
    (hf : Equivariance i P Q f) (hf' : Equivariance i P Q f') (h : p ≫ f = p ≫ f') : f = f' := by
  apply Excision.hom_ext (splits_mem a (𝟙 _ ≫ π P))
  intro T t ht
  obtain ⟨u, g, he⟩ := onFrame a hp _ t ht
  rw [Category.comp_id] at he
  rw [← he, hf, hf', Category.assoc, Category.assoc, h]

private def LocalImage (i : J ⟶ K) (P : Fiber J W) (Q : Fiber K V)
    (p : U ⟶ total P) (q : U ⟶ total Q) (z : Z ⟶ total P) (x : Z ⟶ total Q) : Prop :=
  ∃ (u : Z ⟶ U) (g : Z ⟶ J.X), act P g (u ≫ p) = z ∧ act Q (g ≫ i.hom.hom) (u ≫ q) = x

omit [Flat a.left] [LocallyOfFinitePresentation a.left] [Surjective a.left] in
private lemma image_unique (hp : p ≫ π P = a) {k : Pair a ⟶ J.X}
    (h : Frames a P p k) (h' : Frames a Q q (k ≫ i.hom.hom))
    {z : Z ⟶ total P} {x y : Z ⟶ total Q} (hx : LocalImage i P Q p q z x)
    (hy : LocalImage i P Q p q z y) : x = y := by
  obtain ⟨u, g, hu, rfl⟩ := hx
  obtain ⟨v, l, hv, rfl⟩ := hy
  have he := hu.trans hv.symm
  have huv : u ≫ a = v ≫ a := by
    simpa only [act_π, Category.assoc, hp] using congrArg (· ≫ π P) he
  have hg : g * (pair a u v huv ≫ k) = l := by
    apply free P (v ≫ p)
    rw [act_mul, h u v huv, he]
  rw [← hg, MonObj.mul_comp, Category.assoc, act_mul, h' u v huv]

/-- A frame and its prescribed image with compatible transitions determine an equivariant map. -/
theorem descend (hp : p ≫ π P = a) (b : W ⟶ V) (hq : q ≫ π Q = a ≫ b)
    {k : Pair a ⟶ J.X} (h : Frames a P p k) (h' : Frames a Q q (k ≫ i.hom.hom)) :
    ∃ f : total P ⟶ total Q, f ≫ π Q = π P ≫ b ∧ Equivariance i P Q f ∧ p ≫ f = q := by
  obtain ⟨f, hf, _⟩ := Excision.glue (splits_mem a (π P)) (LocalImage i P Q p q)
    (by
      intro Z z hz
      rw [← Category.id_comp (π P)] at hz
      obtain ⟨u, g, he⟩ := onFrame a hp _ z hz
      rw [Category.comp_id] at he
      exact ⟨_, ⟨u, g, he, rfl⟩, fun _ hy => image_unique a hp h h' hy ⟨u, g, he, rfl⟩⟩)
    (by
      rintro Z T z t x ⟨u, g, rfl, rfl⟩
      exact ⟨t ≫ u, t ≫ g, by rw [Category.assoc, act_comp], by
        rw [Category.assoc, Category.assoc, act_comp]⟩)
  have val {T : Over S} (u : T ⟶ U) (g : T ⟶ J.X) :
      act P g (u ≫ p) ≫ f = act Q (g ≫ i.hom.hom) (u ≫ q) :=
    image_unique a hp h h' (hf _ ⟨u, by rw [act_π, Category.assoc, hp]⟩) ⟨u, g, rfl, rfl⟩
  refine ⟨f, ?_, ?_, ?_⟩
  · apply Excision.hom_ext (splits_mem a (π P))
    intro T t ht
    obtain ⟨u, g, he, hx⟩ := hf t ht
    rw [← Category.assoc, ← hx, act_π, Category.assoc, hq, ← he, ← Category.assoc _ (π P),
      act_π, Category.assoc u p, hp, Category.assoc]
  · intro Z g z
    apply Excision.hom_ext (splits_mem a (z ≫ π P))
    intro T t ht
    obtain ⟨u, l, he⟩ := onFrame a hp z t ht
    rw [← Category.assoc, ← act_comp, ← act_comp, ← Category.assoc t z, ← he, ← act_mul,
      val, val, MonObj.mul_comp, act_mul, Category.assoc]
  · simpa only [Category.id_comp, MonObj.one_comp, act_one] using val (𝟙 _) 1

end Cover
end Langlands.Ngo.Hitchin.ReductionLifting
