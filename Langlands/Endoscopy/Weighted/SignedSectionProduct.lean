import Langlands.Endoscopy.Weighted.SignedChangeSection
import Mathlib.GroupTheory.NoncommPiCoprod

/-! # Evaluation of a section on disjoint inversion sets -/
noncomputable section
namespace Langlands.Endoscopy.Weighted.RootSigns
open scoped Classical

variable {H I U G : Type*} [Group H] [Fintype I] [CommGroup U] [Group G]
  [MulDistribMulAction H G] {s : RootSigns H I} {t : I → U} {j : U →* G} {n : H → G}

/-- A simple reflection at the level of signs, acting trivially on
the coefficient group of the section. -/
structure SimpleLift (s : RootSigns H I) (G : Type*) [Group G] [MulDistribMulAction H G]
    (a : H) (i : I) : Prop where
  single : ∀ k, s.neg a k = true ↔ k = i
  back : s.back a i = i
  fixed : ∀ x : G, a • x = x

namespace Section
variable (d : s.Section t j n)
include d

theorem reduced {a b : H} (he : ∀ i, s.neg a i = true → s.neg b (s.back a i) = false) :
    n (a * b) = n a * a • n b := by
  have e : s.defect t a b = 1 := by
    refine Finset.prod_eq_one fun i _ => ?_
    cases h : s.neg a i with
    | false => rfl
    | true => rw [he i h]; rfl
  rw [d.product,e,map_one,one_mul]

/-- Right multiplication by a based element accounts for all the
ambiguity left by the signs of the inverse images of positive roots. -/
theorem same (base : ∀ b, (∀ i, s.neg b i = false) → n b = 1) {a b : H}
    (he : ∀ i, s.neg a i = s.neg b i) : n a = n b := by
  let c := a⁻¹ * b
  have hc : a * c = b := mul_inv_cancel_left _ _
  have hs (k) : s.neg c k = false := by
    obtain ⟨i,rfl⟩ := (s.back a).surjective k
    have h := s.mul a c i
    rw [hc,← he] at h
    change _ = xor _ (s.neg c (s.back a i)) at h
    cases ha : s.neg a i <;> cases hb : s.neg c (s.back a i) <;> rw [ha,hb] at h <;>
      contradiction
  rw [← hc,d.reduced (fun i _ => hs _),base c hs,smul_one,mul_one]

theorem triple {a b : H} {i k : I} (ha : s.SimpleLift G a i) (hb : s.SimpleLift G b k)
    (hi : i ≠ k) (hk : s.back b i ≠ i) : n (a * (b * a)) = n a * (n b * n a) := by
  have ha' : s.neg a k = false := Bool.eq_false_iff.mpr ((ha.single k).not.mpr hi.symm)
  have hb' : s.neg b i = false := Bool.eq_false_iff.mpr ((hb.single i).not.mpr hi)
  have he : n (b * a) = n b * n a := by
    rw [d.reduced,hb.fixed]
    intro l hl
    rw [(hb.single l).mp hl,hb.back,ha']
  rw [d.reduced,ha.fixed,he]
  intro l hl
  rw [(ha.single l).mp hl,ha.back,s.mul,hb',Bool.false_xor]
  exact Bool.eq_false_iff.mpr ((ha.single _).not.mpr hk)

variable {O A J : Type*} [Fintype O] [Group A] [Group J]
  (m : G →* J) (φ : O → A →* J) (comm : Pairwise fun i k => ∀ u v, Commute (φ i u) (φ k v))
  (a : O → H) (v : O → A)
  (fixed : ∀ k, ∀ x : G, a k • x = x)
  (disj : ∀ k l, k ≠ l → ∀ i, s.neg (a k) i = true → s.neg (a l) i = false)
  (stable : ∀ k l, k ≠ l → ∀ i, s.neg (a l) (s.back (a k) i) = s.neg (a l) i)
  (lift : ∀ k, m (n (a k)) = φ k (v k))
include fixed disj stable lift

private theorem partial_product (S : Finset O) :
    ∃ b, (∀ i, s.neg b i = true ↔ ∃ k ∈ S, s.neg (a k) i = true) ∧
      m (n b) = MonoidHom.noncommPiCoprod φ comm (fun k => if k ∈ S then v k else 1) := by
  induction S using Finset.induction_on with
  | empty => exact ⟨1,by simp [s.one],by rw [d.one,map_one]; simp [← Pi.one_def]⟩
  | @insert k S hk ih =>
    obtain ⟨b,hb,hm⟩ := ih
    have hf (i) : s.neg b (s.back (a k) i) = s.neg b i := by
      apply Bool.eq_iff_iff.mpr
      rw [hb,hb]
      exact exists_congr fun l => and_congr_right fun hl => by
        rw [stable k l (by rintro rfl; contradiction) i]
    have hn (i) (hi : s.neg (a k) i = true) : s.neg b (s.back (a k) i) = false := by
      rw [hf]
      apply Bool.eq_false_iff.mpr
      rintro h
      obtain ⟨l,hl,e⟩ := (hb i).mp h
      rw [disj k l (by rintro rfl; contradiction) i hi] at e
      contradiction
    refine ⟨a k * b,?_,?_⟩
    · intro i
      rw [s.mul]
      change xor _ (s.neg b (s.back (a k) i)) = true ↔ _
      rw [Finset.exists_mem_insert,← hb]
      cases hi : s.neg (a k) i with
      | false => rw [hf]; simp
      | true => rw [hn i hi]; simp
    · rw [d.reduced hn,fixed,map_mul,lift,hm,← MonoidHom.noncommPiCoprod_mulSingle (hcomm := comm),
        ← map_mul]
      apply congrArg
      funext l
      by_cases e : l = k
      · subst l; simp [hk]
      · simp [e]

/-- Evaluate a word from the disjoint inversion sets of the commuting
matrix factors. Only stability of the other inversion sets is needed
from the permutations of the factors. -/
theorem factors (base : ∀ b, (∀ i, s.neg b i = false) → n b = 1) (b : H)
    (cover : ∀ i, s.neg b i = true ↔ ∃ k, s.neg (a k) i = true) :
    m (n b) = MonoidHom.noncommPiCoprod φ comm v := by
  obtain ⟨c,hc,hm⟩ := d.partial_product m φ comm a v fixed disj stable lift Finset.univ
  have he : n b = n c := d.same base (fun i => Bool.eq_iff_iff.mpr (by rw [cover,hc]; simp))
  rw [he,hm]
  simp

end Section
end Langlands.Endoscopy.Weighted.RootSigns
