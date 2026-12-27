import Langlands.Endoscopy.Weighted.SignedSectionProduct

/-! # Disjoint rank-one and rank-two subwords -/
noncomputable section
namespace Langlands.Endoscopy.Weighted.RootSigns
open scoped Classical

variable {H I U G : Type*} [Group H] [CommGroup U] [Group G]
  [MulDistribMulAction H G] {s : RootSigns H I} {t : I → U} {j : U →* G} {n : H → G}

/-- The two simple reflections interchange the other leg with the
highest root as permutations of unordered pairs. -/
structure AdjacentLifts (s : RootSigns H I) (G : Type*) [Group G] [MulDistribMulAction H G] where
  a : H
  b : H
  x : I
  y : I
  z : I
  left : s.SimpleLift G a x
  right : s.SimpleLift G b y
  xy : x ≠ y
  xz : x ≠ z
  yz : y ≠ z
  ay : s.back a y = z
  az : s.back a z = y
  bx : s.back b x = z
  bz : s.back b z = x

namespace AdjacentLifts
variable (r : s.AdjacentLifts G)

def word : H := r.a * (r.b * r.a)

def member (i : I) : Prop := i = r.x ∨ i = r.y ∨ i = r.z

theorem fixed (x : G) : r.word • x = x := by
  rw [word,mul_smul,mul_smul,r.left.fixed,r.right.fixed,r.left.fixed]

theorem neg (i : I) : s.neg r.word i = true ↔ r.member i := by
  have e₁ : s.neg r.b (s.back r.a i) = true ↔ i = r.z := by
    rw [r.right.single,← r.az,Equiv.apply_eq_iff_eq]
  have e₂ : s.neg r.a (s.back r.b (s.back r.a i)) = true ↔ i = r.y := by
    rw [r.left.single,← r.bz,Equiv.apply_eq_iff_eq,← r.ay,Equiv.apply_eq_iff_eq]
  rw [word,s.mul,s.mul]
  change xor (s.neg r.a i) (xor (s.neg r.b (s.back r.a i))
    (s.neg r.a (s.back r.b (s.back r.a i)))) = true ↔ _
  have e₀ := r.left.single i
  unfold member
  have hxy := r.xy
  have hxz := r.xz
  have hyz := r.yz
  cases h₁ : s.neg r.a i <;> cases h₂ : s.neg r.b (s.back r.a i) <;>
    cases h₃ : s.neg r.a (s.back r.b (s.back r.a i)) <;>
    simp only [h₁,h₂,h₃] at e₀ e₁ e₂ <;> grind

theorem not_fixed {i : I} (hi : r.member i) (ha : s.back r.a i = i) (hb : s.back r.b i = i) :
    False := by
  rcases hi with rfl|rfl|rfl
  · exact r.xz (hb.symm.trans r.bx)
  · exact r.yz (ha.symm.trans r.ay)
  · exact r.yz (r.az.symm.trans ha)

theorem back_word {i : I} (ha : s.back r.a i = i) (hb : s.back r.b i = i) : s.back r.word i = i := by
  rw [word,s.back_mul,s.back_mul,ha,hb,ha]

theorem evaluate [Fintype I] (d : s.Section t j n) : n r.word = n r.a * (n r.b * n r.a) :=
  d.triple r.left r.right r.xy (by rw [r.bx]; exact r.xz.symm)

end AdjacentLifts

namespace Section
variable {O A J : Type*} [Fintype I] [Fintype O] [Group A] [Group J]
  (d : s.Section t j n) (base : ∀ b, (∀ i, s.neg b i = false) → n b = 1)
  (m : G →* J) (φ : O → A →* J) (comm : Pairwise fun i k => ∀ u v, Commute (φ i u) (φ k v))
  (b : H)
include d base

theorem simple_factors (a : O → H) (x : O → I) (v : O → A)
    (hs : ∀ k, s.SimpleLift G (a k) (x k)) (hx : Function.Injective x)
    (orth : ∀ k l, k ≠ l → s.back (a k) (x l) = x l)
    (lift : ∀ k, m (n (a k)) = φ k (v k))
    (cover : ∀ i, s.neg b i = true ↔ ∃ k, i = x k) :
    m (n b) = MonoidHom.noncommPiCoprod φ comm v := by
  refine d.factors m φ comm a v (fun k => (hs k).fixed) ?_ ?_ lift base b ?_
  · intro k l h i hi
    exact Bool.eq_false_iff.mpr fun he => h (hx (((hs k).single i).mp hi |>.symm.trans
      (((hs l).single i).mp he)))
  · intro k l h i
    apply Bool.eq_iff_iff.mpr
    rw [(hs l).single,(hs l).single,← orth k l h,Equiv.apply_eq_iff_eq,orth k l h]
  · intro i
    rw [cover]
    exact exists_congr fun k => ((hs k).single i).symm

theorem adjacent_factors (r : O → s.AdjacentLifts G) (u v : O → A)
    (orth : ∀ k l, k ≠ l → ∀ i, (r l).member i →
      s.back (r k).a i = i ∧ s.back (r k).b i = i)
    (left : ∀ k, m (n (r k).a) = φ k (u k)) (right : ∀ k, m (n (r k).b) = φ k (v k))
    (cover : ∀ i, s.neg b i = true ↔ ∃ k, (r k).member i) :
    m (n b) = MonoidHom.noncommPiCoprod φ comm (fun k => u k * v k * u k) := by
  refine d.factors m φ comm (fun k => (r k).word) _ (fun k => (r k).fixed) ?_ ?_ ?_ base b ?_
  · intro k l h i hi
    apply Bool.eq_false_iff.mpr
    intro hl
    obtain ⟨ha,hb⟩ := orth k l h i (((r l).neg _).mp hl)
    exact (r k).not_fixed (((r k).neg _).mp hi) ha hb
  · intro k l h i
    apply Bool.eq_iff_iff.mpr
    have aux (j : I) (hj : s.neg (r l).word j = true) : s.back (r k).word j = j := by
      obtain ⟨ha,hb⟩ := orth k l h j (((r l).neg _).mp hj)
      exact (r k).back_word ha hb
    constructor
    · intro he
      have hx := (s.back (r k).word).injective (aux _ he)
      rwa [hx] at he
    · intro he
      rwa [aux i he]
  · intro k
    rw [(r k).evaluate d,map_mul,map_mul,left,right,map_mul,map_mul,mul_assoc]
  · intro i
    rw [cover]
    exact exists_congr fun k => ((r k).neg i).symm

end Section
end Langlands.Endoscopy.Weighted.RootSigns
