import Langlands.Endoscopy.CoTempered.GoodPartSquare
import Langlands.Endoscopy.CoTempered.GoodPartProof

/-! # Following a marked summand across the induction square -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered
open Langlands.Endoscopy.Classification Packet
open scoped Classical

universe u v w i g r o a

private theorem natural_sum_ne {ι : Type*} {s : Finset ι} (f : ι → ℂ)
    (hn : ∀ j, ∃ n : ℕ, f j = n) {j : ι} (hj : j ∈ s) (hne : f j ≠ 0) :
    ∑ i ∈ s, f i ≠ 0 := by
  choose n he using hn
  simp_rw [he, ← Nat.cast_sum]
  rw [he] at hne
  have h : n j ≠ 0 := by exact_mod_cast hne
  exact_mod_cast (lt_of_lt_of_le (Nat.pos_of_ne_zero h)
    (Finset.single_le_sum (f := n) (fun i _ => Nat.zero_le _) hj)).ne'

theorem InductionSquare.lift {A C G ι : Type*} [Fintype ι] {T : A →₀ ℂ}
    {H : A → G →₀ ℂ} {s : ι → C} {I : C → G →₀ ℂ} (h : InductionSquare T H s I)
    {x : A} {y : G} (h₁ : T x ≠ 0) (h₂ : H x y ≠ 0) : ∃ j, I (s j) y ≠ 0 := by
  have hp (z : A) : ∃ n : ℕ, T z * H z y = n := by
    obtain ⟨m,hm⟩ := h.vertical z
    obtain ⟨n,hn⟩ := h.horizontal z y
    exact ⟨m*n, by rw [hm,hn,Nat.cast_mul]⟩
  have ne := natural_sum_ne _ hp (Finsupp.mem_support_iff.mpr h₁) (mul_ne_zero h₁ h₂)
  have he := congrArg (fun f : G →₀ ℂ => f y) h.exchange
  simp only [Finsupp.finsetSum_apply, Finsupp.smul_apply, smul_eq_mul] at he
  rw [he] at ne
  obtain ⟨j,_,hj⟩ := Finset.exists_ne_zero_of_sum_ne_zero ne
  exact ⟨j,hj⟩

theorem summand_ne {ι G : Type*} [Fintype ι] (f : ι → G) (j : ι) :
    (∑ i, Finsupp.single (f i) (1 : ℂ)) (f j) ≠ 0 := by
  rw [Finsupp.finsetSum_apply]
  refine natural_sum_ne _ ?_ (Finset.mem_univ j) (by simp)
  intro i
  by_cases he : f i = f j
  · exact ⟨1, by simp [he]⟩
  · exact ⟨0, by simp [he]⟩

theorem goodPartSquare : GoodPartSquareStatement.{u,v,w,i,g,r,o,a} := by
  intro W _ _ K B D R x y p q N M hp hq H I ha hi j k T ht hs
  have hj : H ((B.packet p.residual).label j.1) (N.label _ j.2) ≠ 0 := by
    rw [show H ((B.packet p.residual).label j.1) = _ from
      ha ((B.packet p.residual).toSupport j.1)]
    exact summand_ne _ j.2
  obtain ⟨s,hs⟩ := hs.lift ht hj
  have hm := hi (N.matchOcc j) (M.matchOcc ⟨k,s⟩) (by rw [M.preserves,N.preserves]; exact hs)
  let A := hq.1.some ((B.packet q.residual).toSupport k)
  exact ⟨s,hs,hm,hm.restrict hp hq,A.inc s,Function.LeftInverse.injective (A.retract s)⟩

end Langlands.Endoscopy.CoTempered
