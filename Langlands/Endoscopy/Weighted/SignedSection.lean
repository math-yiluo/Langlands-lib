import Langlands.Endoscopy.Weighted.SignedEnlargement

/-! # Multiplication of normalizer sections from simple squares and ascents -/
noncomputable section
namespace Langlands.Endoscopy.Weighted.RootSigns

variable {H I U J : Type*} [Group H] [CommGroup U] [Group J]
  (s : RootSigns H I) (t : I → U)

section Products
variable [Fintype I]

/-- Multiply the labels of the positive roots that change sign twice. -/
def defect (h k : H) : U :=
  ∏ i, if s.neg h i && s.neg k (s.back h i) then t i else 1

theorem defect_assoc (h k l : H) :
    s.defect t h k * s.defect t (h * k) l =
      s.defect (t ∘ s.perm h) k l * s.defect t h (k * l) := by
  unfold defect
  rw [← Equiv.prod_comp (s.back h) (fun i =>
    if s.neg k i && s.neg l (s.back k i) then (t ∘ s.perm h) i else 1),
    ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [s.mul, s.mul, s.back_mul, Function.comp_apply,
    show s.perm h (s.back h i) = i from (s.perm h).apply_symm_apply i]
  unfold back
  cases s.neg h i <;> cases s.neg k ((s.perm h).symm i) <;>
    cases s.neg l ((s.perm k).symm ((s.perm h).symm i)) <;> simp

theorem defect_single (h k : H) (i : I) (hk : ∀ b, s.neg k b = true ↔ b = i) :
    s.defect t h k = if s.neg h (s.perm h i) then t (s.perm h i) else 1 := by
  classical
  unfold defect
  rw [Finset.prod_eq_single (s.perm h i)]
  · simp [back,hk]
  · intro b _ hb
    have he : s.back h b ≠ i := fun e => hb ((s.perm h).symm_apply_eq.mp e)
    simp [hk,he]
  · simp

end Products

variable [MulDistribMulAction H J] (j : U →* J) (n : H → J)

/-- A generator is either based or a simple reflection. For a simple
reflection only its square and multiplication on ascents are specified. -/
def Step (k : H) : Prop :=
  ((∀ i, s.neg k i = false) ∧ ∀ h, n h * h • n k = n (h * k)) ∨
  ∃ i, (∀ b, s.neg k b = true ↔ b = i) ∧ k * k = 1 ∧ n k * k • n k = j (t i) ∧
    ∀ h, s.neg h (s.perm h i) = false → n h * h • n k = n (h * k)

/-- The section acts on the labels by permutation, as for coroots at
$-1$. Its allowed steps generate the acting group as a monoid. -/
structure Section : Prop where
  one : n 1 = 1
  transport : ∀ h i, n h * h • j (t i) = j (t (s.perm h i)) * n h
  generates : Submonoid.closure {k | s.Step t j n k} = ⊤

namespace Section
variable {s t j n} (d : s.Section t j n) [Fintype I]
include d

theorem generator (h k : H) (hk : s.Step t j n k) :
    n h * h • n k = j (s.defect t h k) * n (h * k) := by
  rcases hk with ⟨hp,hm⟩ | ⟨i,hi,hk,hs,ha⟩
  · simp [hm,defect,hp]
  rw [s.defect_single t h k i hi]
  cases he : s.neg h (s.perm h i)
  · simpa using ha h he
  have hki : s.perm k i = i := by
    have h₁ := s.mul k k i
    rw [hk, s.one, (hi i).mpr rfl] at h₁
    have h₂ : s.neg k ((s.perm k).symm i) = true := by
      cases hf : s.neg k ((s.perm k).symm i)
      · rw [hf] at h₁
        contradiction
      · rfl
    exact ((s.perm k).symm_apply_eq.mp ((hi _).mp h₂)).symm
  have hm : s.perm (h * k) i = s.perm h i := by rw [map_mul, Equiv.Perm.mul_apply, hki]
  have hu : s.neg (h * k) (s.perm (h * k) i) = false := by
    rw [hm, s.mul, he, Equiv.symm_apply_apply, (hi i).mpr rfl]
    rfl
  have e := ha (h * k) hu
  rw [mul_assoc,hk,mul_one] at e
  simp only [ite_true]
  calc
    _ = (n (h * k) * (h * k) • n k) * h • n k := by rw [e]
    _ = n (h * k) * (h * k) • (n k * k • n k) := by
      rw [smul_mul', ← mul_smul, mul_assoc h, hk, mul_one, mul_assoc]
    _ = _ := by rw [hs, d.transport, hm]

theorem move (h k l : H) :
    n h * h • j (s.defect t k l) = j (s.defect (t ∘ s.perm h) k l) * n h := by
  rw [← mul_inv_eq_iff_eq_mul]
  let f := (MulAut.conj (n h)).toMonoidHom.comp
    (((MulDistribMulAction.toMulAut H J) h).toMonoidHom.comp j)
  change f (s.defect t k l) = _
  unfold defect
  classical
  induction (Finset.univ : Finset I) using Finset.induction_on with
  | empty => simp
  | @insert i u hi ih =>
    rw [Finset.prod_insert hi, Finset.prod_insert hi, map_mul, map_mul, ih]
    congr 1
    split
    · exact mul_inv_eq_iff_eq_mul.mpr (d.transport h i)
    · rw [map_one,map_one]

theorem product (h k : H) :
    n h * h • n k = j (s.defect t h k) * n (h * k) := by
  let S : Submonoid H :=
    { carrier := {b | ∀ a, n a * a • n b = j (s.defect t a b) * n (a * b)}
      one_mem' := by intro a; simp [d.one,defect,s.one]
      mul_mem' := by
        intro b c hb hc a
        change ∀ x, n x * x • n b = j (s.defect t x b) * n (x * b) at hb
        change ∀ x, n x * x • n c = j (s.defect t x c) * n (x * c) at hc
        have eq := congrArg (fun y => n a * a • y) (hc b)
        rw [smul_mul', ← mul_smul, ← mul_assoc, hb, mul_assoc, hc, ← mul_assoc, ← map_mul,
          s.defect_assoc, map_mul, mul_assoc a, mul_assoc, smul_mul', ← mul_assoc (n a),
          d.move, mul_assoc] at eq
        exact mul_left_cancel eq.symm }
  have hS : Submonoid.closure {b | s.Step t j n b} ≤ S :=
    Submonoid.closure_le.mpr fun b hb a => d.generator a b hb
  rw [d.generates] at hS
  exact hS (show k ∈ (⊤ : Submonoid H) from trivial) h

end Section
end Langlands.Endoscopy.Weighted.RootSigns
