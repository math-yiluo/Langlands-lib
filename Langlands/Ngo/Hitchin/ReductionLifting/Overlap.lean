import Langlands.Ngo.Hitchin.ReductionLifting.TransitionsOnPoints

/-! # A transition between two solutions on an affine overlap -/

noncomputable section
universe u
open CategoryTheory AlgebraicGeometry
open CategoryTheory.Limits hiding pair
open scoped CategoryTheory.MonObj

namespace Langlands.Ngo.Hitchin.ReductionLifting.Problem
open Cover

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

variable {S : Scheme.{u}} {U V V' W Y Z T : Over S} {J K : GroupScheme S}
  {D : Param.{u}} {s : Y.left ⟶ Spec D.C} {i : J ⟶ K} {a : U ⟶ Y} {f : V ⟶ U} {g : V' ⟶ U}
  {r : Transition (f ≫ a) J} {r' : Transition (g ≫ a) J}

lemma via {u : Z ⟶ V} {v : Z ⟶ V'} (h : u ≫ f ≫ a = v ≫ g ≫ a) :
    (u ≫ f) ≫ a = (v ≫ g) ≫ a := by rw [Category.assoc, Category.assoc, h]

/-- Mixed transitions, with the two cocycle identities using both pieces. -/
structure Bridge (L : Problem D s i a) (r : Transition (f ≫ a) J) (r' : Transition (g ≫ a) J) where
  val : ∀ {Z : Over S} (u : Z ⟶ V) (v : Z ⟶ V'), u ≫ f ≫ a = v ≫ g ≫ a → (Z ⟶ J.X)
  nat : ∀ {Z T : Over S} (t : T ⟶ Z) (u : Z ⟶ V) (v : Z ⟶ V') (h : u ≫ f ≫ a = v ≫ g ≫ a)
    (k : (t ≫ u) ≫ f ≫ a = (t ≫ v) ≫ g ≫ a), t ≫ val u v h = val (t ≫ u) (t ≫ v) k
  fits : ∀ {Z : Over S} (u : Z ⟶ V) (v : Z ⟶ V') (h : u ≫ f ≫ a = v ≫ g ≫ a),
    L.Fits (u ≫ f) (v ≫ g) (via h) (val u v h)
  left : ∀ {Z : Over S} (u v : Z ⟶ V) (w : Z ⟶ V') (h : u ≫ f ≫ a = v ≫ f ≫ a)
    (k : v ≫ f ≫ a = w ≫ g ≫ a), r.val u v h * val v w k = val u w (h.trans k)
  right : ∀ {Z : Over S} (u : Z ⟶ V) (v w : Z ⟶ V') (h : u ≫ f ≫ a = v ≫ g ≫ a)
    (k : v ≫ g ≫ a = w ≫ g ≫ a), val u v h * r'.val v w k = val u w (h.trans k)

section
variable (L : Problem D s i a) (b : T ⟶ W) (j : W ⟶ Y) (l : T ⟶ V) (m : T ⟶ V')
  (hl : l ≫ f ≫ a = b ≫ j) (hm : m ≫ g ≫ a = b ≫ j)

private lemma over_eq (hl : l ≫ f ≫ a = b ≫ j) (hm : m ≫ g ≫ a = b ≫ j)
    (u v : Z ⟶ T) (h : u ≫ b = v ≫ b) : (u ≫ l) ≫ f ≫ a = (v ≫ m) ≫ g ≫ a := by
  rw [Category.assoc, Category.assoc v, hl, hm, ← Category.assoc u, h, Category.assoc]

private lemma param_eq (hm : m ≫ g ≫ a = b ≫ j) (u : Z ⟶ T) :
    ((u ≫ m) ≫ g).left ≫ a.left ≫ s = u.left ≫ b.left ≫ j.left ≫ s := by
  have h := congrArg (·.left) hm
  simp only [Over.comp_left] at h
  simpa only [Over.comp_left, Category.assoc] using congrArg (fun x => u.left ≫ x ≫ s) h

include hl hm in
private theorem compare_over [Smooth J.X.hom] [Smooth K.X.hom] [IsAffine T.left]
    [IsAffine W.left] [Flat b.left] [Surjective b.left]
    (hr : L.Solves f r) (hr' : L.Solves g r') :
    ∃ x : T ⟶ J.X,
      (∀ {Z : Over S} (u : Z ⟶ T), L.Fits ((u ≫ l) ≫ f) ((u ≫ m) ≫ g)
        (via (over_eq b j l m hl hm u u rfl)) (u ≫ x)) ∧
      (∀ {Z : Over S} (u v : Z ⟶ T) (h : u ≫ b = v ≫ b),
        (u ≫ x) * r'.val (u ≫ m) (v ≫ m) (over_eq b j m m hm hm u v h) =
        r.val (u ≫ l) (v ≫ l) (over_eq b j l l hl hl u v h) * (v ≫ x)) := by
  let R := r.pull b l (over_eq b j l l hl hl)
  let R' := r'.pull b m (over_eq b j m m hm hm)
  let e := L.e.val (l ≫ f) (m ≫ g) (via (hl.trans hm.symm))
  have ev {Z : Over S} (u : Z ⟶ T) : u ≫ e =
      L.e.val ((u ≫ l) ≫ f) ((u ≫ m) ≫ g) (via (over_eq b j l m hl hm u u rfl)) := by
    simp only [Category.assoc]
    apply L.e.nat
  have rr : R.Law := hr.law.pull r b l _
  have rr' : R'.Law := hr'.law.pull r' b m _
  have hi : Intertwines b (R.hom ≫ i.hom.hom) (R'.hom ≫ i.hom.hom) (e ≫ i.hom.hom) := by
    intro Z u v h
    have p := hr.fits _ _ (over_eq b j l l hl hl u v h) (via (over_eq b j l l hl hl u v h))
    have q := hr'.fits _ _ (over_eq b j m m hm hm u v h) (via (over_eq b j m m hm hm u v h))
    simp only [← Category.assoc, Transition.eval, ev, R, R', Transition.pull]
    rw [p.1, q.1, L.image, L.image]
  obtain ⟨x, hx, ht, he⟩ := Cover.compare b i R.hom R'.hom e D (j.left ≫ s) rr.cocycle rr'.cocycle hi
    (by
      intro Z u v h hv
      have p := hr.fits _ _ (over_eq b j l l hl hl u v h) (via (over_eq b j l l hl hl u v h))
      have q := hr'.fits _ _ (over_eq b j m m hm hm u v h) (via (over_eq b j m m hm hm u v h))
      have hv₁ : D.Vanishes (((v ≫ l) ≫ f).left ≫ a.left ≫ s) := by rw [param_eq b j l hl]; exact hv
      have hv₂ : D.Vanishes (((v ≫ m) ≫ g).left ≫ a.left ≫ s) := by rw [param_eq b j m hm]; exact hv
      simp only [Transition.eval, ev, R, R', Transition.pull]
      rw [p.2 hv₁, q.2 hv₂, L.red _ _ _ _ _ hv₂, L.red _ _ _ _ _ hv₂])
  refine ⟨x, ?_, ?_⟩
  · intro Z u
    constructor
    · rw [Category.assoc, he, ← Category.assoc, ev]
    · intro hu
      rw [param_eq (s := s) b j m hm] at hu
      rw [hx u hu, ev]
  · intro Z u v h
    simpa only [Transition.eval, R, R', Transition.pull] using ht u v h

end

variable (L : Problem D s i a)

/-- Apply affine comparison to the two lifted transitions on the common cover.
The two mixed cocycle identities are obtained by holding one coordinate fixed. -/
theorem bridge [Smooth J.X.hom] [Smooth K.X.hom]
    (hr : L.Solves f r) (hr' : L.Solves g r')
    (b : T ⟶ W) (j : W ⟶ Y) [Mono j] (l : T ⟶ V) (m : T ⟶ V')
    (pb : IsPullback l m (f ≫ a) (g ≫ a)) (hl : l ≫ f ≫ a = b ≫ j)
    [IsAffine T.left] [IsAffine W.left] [Flat b.left] [Surjective b.left] :
    Nonempty (Bridge L r r') := by
  have hm : m ≫ g ≫ a = b ≫ j := pb.w.symm.trans hl
  obtain ⟨x, hx, he⟩ := compare_over L b j l m hl hm hr hr'
  have eq {Z : Over S} (u v : Z ⟶ V) (w z : Z ⟶ V')
      (h : u ≫ f ≫ a = w ≫ g ≫ a) (k : v ≫ f ≫ a = z ≫ g ≫ a)
      (huv : u ≫ f ≫ a = v ≫ f ≫ a) (hwz : w ≫ g ≫ a = z ≫ g ≫ a) :
      (pb.lift u w h ≫ x) * r'.val w z hwz = r.val u v huv * (pb.lift v z k ≫ x) := by
    have h₀ : pb.lift u w h ≫ b = pb.lift v z k ≫ b := by
      apply (cancel_mono j).mp
      rw [Category.assoc, Category.assoc, ← hl, pb.lift_fst_assoc, pb.lift_fst_assoc, huv]
    simpa only [pb.lift_fst, pb.lift_snd] using he _ _ h₀
  refine ⟨⟨fun u v h => pb.lift u v h ≫ x, ?_, ?_, ?_, ?_⟩⟩
  · intro Z T t u v h k
    rw [← Category.assoc]
    congr 1
    apply pb.hom_ext <;> simp only [Category.assoc, pb.lift_fst, pb.lift_snd]
  · intro Z u v h
    simpa only [pb.lift_fst, pb.lift_snd] using hx (pb.lift u v h)
  · intro Z u v w h k
    simpa only [hr'.law.diag, mul_one] using (eq u v w w (h.trans k) k h rfl).symm
  · intro Z u v w h k
    simpa only [hr.law.diag, one_mul] using eq u u v w h (h.trans k) rfl k

end Langlands.Ngo.Hitchin.ReductionLifting.Problem
