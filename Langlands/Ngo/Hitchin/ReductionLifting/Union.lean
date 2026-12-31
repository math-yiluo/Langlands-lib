import Langlands.Ngo.Hitchin.ReductionLifting.Pieces
import Langlands.Ngo.Hitchin.ReductionLifting.FrameMaps

/-! # Gluing transitions on a disjoint union of refinements -/

noncomputable section
universe u
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
open CategoryTheory.Limits hiding pair
open Langlands.GroupScheme.FppfTorsor
open Langlands.GroupScheme.FppfTorsor.Excision hiding base
open Langlands.AlgebraicGeometry.AlgebraicSpace (fppfTopology)

namespace Langlands.Ngo.Hitchin.ReductionLifting.Problem
open Cover Piece

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

variable {S : Scheme.{u}} {U V V' Y Z T B : Over S} {J K : GroupScheme S}
  {D : Param.{u}} {s : Y.left ⟶ Spec D.C} {i : J ⟶ K} {a : U ⟶ Y} {f : V ⟶ U} {g : V' ⟶ U}
  {r : Transition (f ≫ a) J} {r' : Transition (g ≫ a) J} {L : Problem D s i a} {d : B ⟶ U}

structure Partition (f : V ⟶ U) (g : V' ⟶ U) (d : B ⟶ U) where
  l : V ⟶ B
  m : V' ⟶ B
  hl : l ≫ d = f
  hm : m ≫ d = g
  ol : IsOpenImmersion l.left
  om : IsOpenImmersion m.left
  disj : ∀ (x : V.left) (y : V'.left), l.left x ≠ m.left y
  cover : ∀ x : B.left, x ∈ Set.range l.left ∨ x ∈ Set.range m.left

namespace Partition
variable (P : Partition f g d)

abbrev incl (u : Piece V V' Z) : Z ⟶ B := Piece.map P.l P.m u

lemma incl_map (u : Piece V V' Z) : P.incl u ≫ d = Piece.map f g u := by
  cases u <;> simp only [incl, Piece.map, Sum.elim_inl, Sum.elim_inr, Category.assoc, P.hl, P.hm]

lemma inj [Nonempty Z.left] (u v : Piece V V' Z) (e : P.incl u = P.incl v) : u = v := by
  have := P.ol
  have := P.om
  obtain ⟨z⟩ := ‹Nonempty Z.left›
  cases u with
  | inl u =>
    cases v with
    | inl v =>
      exact congrArg Sum.inl (Over.OverMorphism.ext ((cancel_mono P.l.left).mp (congrArg (·.left) e)))
    | inr v => exact (P.disj (u.left z) (v.left z) (congrArg (fun b => b.left z) e)).elim
  | inr u =>
    cases v with
    | inl v => exact (P.disj (v.left z) (u.left z) (congrArg (fun b => b.left z) e.symm)).elim
    | inr v =>
      exact congrArg Sum.inr (Over.OverMorphism.ext ((cancel_mono P.m.left).mp (congrArg (·.left) e)))

def sieve (z : Z ⟶ B) : Sieve Z where
  arrows T t := ∃ u : Piece V V' T, P.incl u = t ≫ z
  downward_closed := by
    rintro T W t ⟨u, hu⟩ w
    exact ⟨pre w u, by rw [incl, pre_map, ← incl, hu, Category.assoc]⟩

lemma mem (z : Z ⟶ B) : P.sieve z ∈ fppfTopology S Z := by
  have := P.ol
  have := P.om
  apply coverOfPoints
  intro x
  rcases P.cover (z.left x) with h | h
  · let T := Over.mk (pullback.fst z.left P.l.left ≫ Z.hom)
    let t : T ⟶ Z := Over.homMk (pullback.fst _ _) rfl
    let u : T ⟶ V := Over.homMk (pullback.snd _ _) (by
      change _ = pullback.fst z.left P.l.left ≫ Z.hom
      rw [← Over.w P.l, ← Over.w z, pullback.condition_assoc])
    exact ⟨T, t, ⟨.inl u, Over.OverMorphism.ext pullback.condition.symm⟩,
      inferInstanceAs (Flat (pullback.fst z.left P.l.left)),
      inferInstanceAs (LocallyOfFinitePresentation (pullback.fst z.left P.l.left)),
      show x ∈ Set.range (pullback.fst z.left P.l.left) from by rw [Scheme.Pullback.range_fst]; exact h⟩
  · let T := Over.mk (pullback.fst z.left P.m.left ≫ Z.hom)
    let t : T ⟶ Z := Over.homMk (pullback.fst _ _) rfl
    let u : T ⟶ V' := Over.homMk (pullback.snd _ _) (by
      change _ = pullback.fst z.left P.m.left ≫ Z.hom
      rw [← Over.w P.m, ← Over.w z, pullback.condition_assoc])
    exact ⟨T, t, ⟨.inr u, Over.OverMorphism.ext pullback.condition.symm⟩,
      inferInstanceAs (Flat (pullback.fst z.left P.m.left)),
      inferInstanceAs (LocallyOfFinitePresentation (pullback.fst z.left P.m.left)),
      show x ∈ Set.range (pullback.fst z.left P.m.left) from by rw [Scheme.Pullback.range_fst]; exact h⟩

variable (x : Bridge L r r')

private def localVal (t : Z ⟶ Pair (d ≫ a)) (y : Z ⟶ J.X) : Prop :=
  ∃ (u v : Piece V V' Z) (h : Same a f g u v),
    P.incl u = t ≫ p₁ (d ≫ a) ∧ P.incl v = t ≫ p₂ (d ≫ a) ∧ y = x.mixed u v h

private lemma uniq (t : Z ⟶ Pair (d ≫ a)) (y y' : Z ⟶ J.X)
    (h : P.localVal x t y) (h' : P.localVal x t y') : y = y' := by
  cases isEmpty_or_nonempty Z.left with
  | inl h₀ => exact Over.OverMorphism.ext (isInitialOfIsEmpty.hom_ext _ _)
  | inr h₀ =>
    obtain ⟨u, v, h, hu, hv, rfl⟩ := h
    obtain ⟨u', v', h', hu', hv', rfl⟩ := h'
    obtain rfl := P.inj u u' (hu.trans hu'.symm)
    obtain rfl := P.inj v v' (hv.trans hv'.symm)
    rfl

lemma combined : ∃ R : Transition (d ≫ a) J,
    ∀ {Z : Over S} (u v : Piece V V' Z) (h : P.incl u ≫ d ≫ a = P.incl v ≫ d ≫ a)
      (k : Same a f g u v), R.val (P.incl u) (P.incl v) h = x.mixed u v k := by
  let p := p₁ (d ≫ a)
  let q := p₂ (d ≫ a)
  obtain ⟨y, hy, _⟩ := Excision.glue ((fppfTopology S).intersection_covering (P.mem p) (P.mem q))
    (P.localVal x) (by
      rintro Z t ⟨⟨u, hu⟩, ⟨v, hv⟩⟩
      have k : Same a f g u v := by
        unfold Same
        rw [← P.incl_map, ← P.incl_map, hu, hv]
        simp only [Category.assoc]
        exact congrArg (t ≫ ·) (show p ≫ d ≫ a = q ≫ d ≫ a from pullback.condition)
      exact ⟨_, ⟨u, v, k, hu, hv, rfl⟩, fun z hz => P.uniq x t z _ hz ⟨u, v, k, hu, hv, rfl⟩⟩)
    (by
      rintro Z T t w y ⟨u, v, k, hu, hv, rfl⟩
      refine ⟨pre w u, pre w v, same_pre w k, ?_, ?_, x.mixed_nat w u v k⟩
      · rw [incl, pre_map, ← incl, hu, Category.assoc]
      · rw [incl, pre_map, ← incl, hv, Category.assoc])
  refine ⟨Transition.ofHom _ y, ?_⟩
  intro Z u v h k
  let t := pair (d ≫ a) (P.incl u) (P.incl v) h
  have hu : P.incl u = t ≫ p := (pullback.lift_fst _ _ _).symm
  have hv : P.incl v = t ≫ q := (pullback.lift_snd _ _ _).symm
  exact P.uniq x t _ _ (hy t ⟨⟨u, hu⟩, ⟨v, hv⟩⟩) ⟨u, v, k, hu, hv, rfl⟩

lemma same_of {u v : Piece V V' Z} (h : P.incl u ≫ d ≫ a = P.incl v ≫ d ≫ a) :
    Same a f g u v := by
  unfold Same
  rw [← P.incl_map, ← P.incl_map, Category.assoc, Category.assoc, h]

lemma check_law (R : Transition (d ≫ a) J)
    (H : ∀ {Z : Over S} (u v w : Piece V V' Z)
      (h : P.incl u ≫ d ≫ a = P.incl v ≫ d ≫ a) (k : P.incl v ≫ d ≫ a = P.incl w ≫ d ≫ a),
      R.val (P.incl u) (P.incl v) h * R.val (P.incl v) (P.incl w) k =
        R.val (P.incl u) (P.incl w) (h.trans k)) : R.Law := by
  intro Z u v w h k
  apply Excision.hom_ext ((fppfTopology S).intersection_covering (P.mem u)
    ((fppfTopology S).intersection_covering (P.mem v) (P.mem w)))
  rintro T t ⟨⟨u', hu⟩, ⟨v', hv⟩, ⟨w', hw⟩⟩
  have h' : (t ≫ u) ≫ d ≫ a = (t ≫ v) ≫ d ≫ a := by rw [Category.assoc, Category.assoc, h]
  have k' : (t ≫ v) ≫ d ≫ a = (t ≫ w) ≫ d ≫ a := by rw [Category.assoc, Category.assoc, k]
  rw [MonObj.comp_mul, R.nat _ _ _ h h', R.nat _ _ _ k k', R.nat _ _ _ _ (h'.trans k')]
  have hu' : P.incl u' ≫ d ≫ a = P.incl v' ≫ d ≫ a := by rw [hu, hv, h']
  have hv' : P.incl v' ≫ d ≫ a = P.incl w' ≫ d ≫ a := by rw [hv, hw, k']
  simpa only [hu, hv, hw] using H u' v' w' hu' hv'

lemma check_fits (R : Transition (d ≫ a) J) (u v : Z ⟶ B) (h : u ≫ d ≫ a = v ≫ d ≫ a)
    (H : ∀ {Z : Over S} (u v : Piece V V' Z) (h : P.incl u ≫ d ≫ a = P.incl v ≫ d ≫ a),
      L.Fits (P.incl u ≫ d) (P.incl v ≫ d) (via h) (R.val (P.incl u) (P.incl v) h)) :
    L.Fits (u ≫ d) (v ≫ d) (via h) (R.val u v h) := by
  have hc := (fppfTopology S).intersection_covering (P.mem u) (P.mem v)
  have aux {T : Over S} (t : T ⟶ Z) (ht : (P.sieve u ⊓ P.sieve v) t) :
      L.Fits (t ≫ u ≫ d) (t ≫ v ≫ d) (by simp only [Category.assoc, h]) (t ≫ R.val u v h) := by
    obtain ⟨⟨u', hu⟩, ⟨v', hv⟩⟩ := ht
    have h' : (t ≫ u) ≫ d ≫ a = (t ≫ v) ≫ d ≫ a := by rw [Category.assoc, Category.assoc, h]
    have hu' : P.incl u' ≫ d ≫ a = P.incl v' ≫ d ≫ a := by rw [hu, hv, h']
    rw [R.nat _ _ _ h h']
    simpa only [hu, hv, Category.assoc] using H u' v' hu'
  constructor
  · apply Excision.hom_ext hc
    intro T t ht
    rw [← Category.assoc, ← Category.assoc t (L.e.val _ _ _),
      L.e.nat _ _ _ _ (by simp only [Category.assoc, h])]
    exact (aux t ht).1
  · intro hv
    apply Excision.hom_ext hc
    intro T t ht
    rw [L.e.nat _ _ _ _ (by simp only [Category.assoc, h])]
    exact (aux t ht).2 (by simpa only [Over.comp_left, Category.assoc] using hv.pre t.left)

/-- Glue the four transition maps along the two open summands. -/
theorem solve_union (hr : L.Solves f r) (hr' : L.Solves g r') (x : Bridge L r r')
    (P : Partition f g d) : ∃ R, L.Solves d R := by
  obtain ⟨R, hR⟩ := P.combined x
  refine ⟨R, P.check_law R ?_, ?_⟩
  · intro Z u v w h k
    rw [hR _ _ h (P.same_of h), hR _ _ k (P.same_of k), hR _ _ _ (P.same_of (h.trans k))]
    exact x.mixed_law hr hr' _ _ _ _ _
  · intro Z u v h k
    apply P.check_fits R u v h
    intro T p q hp
    rw [hR _ _ hp (P.same_of hp)]
    simp only [P.incl_map]
    exact x.mixed_fits hr hr' _ _ _

end Partition
end Langlands.Ngo.Hitchin.ReductionLifting.Problem
