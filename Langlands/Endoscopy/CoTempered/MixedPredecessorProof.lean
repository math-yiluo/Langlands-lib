import Langlands.Endoscopy.CoTempered.MixedPredecessor

/-! # Removing pairs and inducing back on the shortened line -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered
open Langlands.Endoscopy.ECR Finsupp Multiset
open scoped Classical
universe w v a
namespace MixedPredecessor
variable {W : Type w} [DecidableEq W] {φ : Multiset (W × ℕ)} {p : W → ℕ → ℂ}
    {X : JacquetSpectrum.{w,v,a} W} {C : StarChain φ p}

/-- Extract pairs above a positive residual multiplicity, using branching
only on inductions that return to a submultiset of the initial parameter. -/
theorem extractPairs {S : DerivativeSystem.{w,v} W} {U : Type a} (j : S.Rep ↪ U)
    (A : Module.End ℕ (U →₀ ℕ)) (z : W × ℕ)
    (remove : ∀ ξ, S.param ξ ≤ φ → 2 ≤ (S.param ξ).count z →
      ∃ u, single (j ξ) 1 ≤ A (single (j u) 1) ∧
        PairRestriction S j u A (replicate 2 z) ∧ ∀ y, A (single (j u) 1) y ≤ 1)
    (sep : ∀ ψ, SeparatesAt S ψ) (k : ℕ) (hk : 0 < k) (l : ℕ) (σ : S.Rep)
    (hle : S.param σ ≤ φ) (hc : (S.param σ).count z = k + 2*l) :
    ∃ s, (S.param s).count z = k ∧ (A ^ l) (single (j s) 1) = single (j σ) 1 ∧
      S.param σ = S.param s + replicate (2*l) z ∧
      ∀ b e, (b,e) ∈ S.param s → S.gen σ b e = S.gen s b e := by
  induction l generalizing σ with
  | zero => exact ⟨σ,by simpa using hc,by simp,by simp,fun _ _ _ => rfl⟩
  | succ l ih =>
    obtain ⟨r,hr,H,hs⟩ := remove σ hle (by omega)
    obtain ⟨hp,hg⟩ := H.member hr
    rw [hp,count_add,count_replicate_self] at hc
    have small : S.param r ≤ φ := (le_self_add).trans (hp ▸ hle : S.param r + replicate 2 z ≤ φ)
    have sub : replicate 2 z ⊆ S.param r := by
      intro x hx
      rw [eq_of_mem_replicate hx]
      exact count_pos.mp (by omega)
    have hn : A (single (j r) 1) ≠ 0 := by
      intro h
      have := single_le_iff.mp hr
      simp [h] at this
    obtain ⟨t,ht,_⟩ := H.irreducible sub (sep _) hs hn
    have eq : j t = j σ := by
      by_contra ne
      have := single_le_iff.mp hr
      rw [ht,single_eq_of_ne' ne] at this
      exact Nat.not_succ_le_zero _ this
    obtain ⟨s,hs',he,hsr,hgs⟩ := ih r small (by omega)
    refine ⟨s,hs',?_,?_,?_⟩
    · rw [pow_succ',Module.End.mul_apply,he,ht,eq]
    · rw [hp,hsr,add_assoc,← replicate_add, Nat.mul_succ]
    · intro b e hb
      exact (hg b e (by rw [hsr]; exact subset_add_left hb)).trans (hgs b e hb)

omit [DecidableEq W] in
private theorem of_single {S : DerivativeSystem.{w,v} W} {U : Type a} {j : S.Rep ↪ U}
    {A : Module.End ℕ (U →₀ ℕ)} {s t : S.Rep} {extra : Multiset (W × ℕ)}
    (he : A (single (j s) 1) = single (j t) 1) (hp : S.param t = S.param s + extra)
    (hg : ∀ b e, (b,e) ∈ S.param s → S.gen t b e = S.gen s b e) :
    PairRestriction S j s A extra := by
  intro y hy
  by_cases eq : j t = y
  · exact ⟨t,eq,hp,hg⟩
  · simp [he,eq] at hy

private theorem add_step (C : StarChain φ p) (l : ℕ) :
    JacquetBlocks.added C.ρ C.d (2*l) + JacquetBlocks.added C.ρ C.d 2 =
      JacquetBlocks.added C.ρ C.d (2*(l+1)) := by
  simp only [JacquetBlocks.added,Nat.mul_succ]
  split
  · rw [replicate_add]
  · rw [zero_add]

private theorem interior {Y : Line X C} {σ : X.Rep} (D : Reduction Y σ)
    (sep : ∀ ψ, SeparatesAt X.system ψ) (hc : C.lower) (l : ℕ) (hl : l ≤ D.l) :
    ∃ τ, (Y.B ^ l) (single (X.code D.r) 1) = single (X.code τ) 1 ∧
      X.param τ = X.param D.r + JacquetBlocks.added C.ρ C.d (2*l) ∧
      ∀ b e, (b,e) ∈ X.param τ → (b,e) ∈ X.param D.r ∧ X.gen τ b e = X.gen D.r b e := by
  induction l with
  | zero =>
    refine ⟨D.r,by simp,?_,fun _ _ h => ⟨h,rfl⟩⟩
    simp [JacquetBlocks.added]
  | succ l ih =>
    obtain ⟨u,hu,hp,hg⟩ := ih (by omega)
    have le : X.param u + JacquetBlocks.added C.ρ C.d 2 ≤ C.afterEven := by
      rw [hp,add_assoc,add_step,StarChain.afterEven]
      have ht : φ - replicate C.m (C.ρ,C.d) = X.param D.r := by
        exact (congrArg (fun z => z - replicate C.m (C.ρ,C.d)) D.origin).trans (add_tsub_cancel_right _ _)
      rw [ht]
      apply add_le_add_right
      unfold JacquetBlocks.added
      split
      · obtain ⟨n,hn⟩ := Nat.exists_eq_add_of_le
          (show 2 * (l+1) ≤ C.m - 2 by have := D.size; omega)
        rw [hn,replicate_add]
        exact le_self_add
      · exact le_rfl
    obtain ⟨H,simple⟩ := Y.short u le
    have old : JacquetBlocks.added C.ρ C.d 2 ⊆ X.param u := by
      intro z hz
      unfold JacquetBlocks.added at hz
      split at hz
      next hd =>
        rw [eq_of_mem_replicate hz,hp]
        apply subset_add_left
        have mem := hc.resolve_left (by omega)
        have mem := mem_add.mp (show (C.ρ,C.d-2) ∈ X.param D.r + replicate C.m (C.ρ,C.d) from
          (congrArg (fun z => (C.ρ,C.d-2) ∈ z) D.origin).mp mem)
        exact mem.resolve_right fun h => by
          have := congrArg Prod.snd (eq_of_mem_replicate h)
          change C.d - 2 = C.d at this
          omega
      next => simp at hz
    obtain ⟨t,ht,htp,htg⟩ := H.irreducible old (sep _) simple
      (fun h => single_ne_zero.mpr one_ne_zero (Y.faithful _ h))
    change X.param t = X.param u + JacquetBlocks.added C.ρ C.d 2 at htp
    refine ⟨t,by rw [pow_succ',Module.End.mul_apply,hu]; exact ht,by rw [htp,hp,add_assoc,add_step],?_⟩
    intro b e h
    have hm : (b,e) ∈ X.param u := (mem_add.mp (htp ▸ h)).elim id (fun h => old h)
    exact ⟨(hg b e hm).1,(htg b e h).trans (hg b e hm).2⟩

end MixedPredecessor
open MixedPredecessor

theorem mixedPredecessor : MixedPredecessorStatement.{w,v,a} := by
  intro W dec φ p X C Y σ hc hp sep
  obtain ⟨j,hj⟩ := hc.2.2.2
  let l := j - 1
  have size : C.m = 2 + 2*l := by have := hc.2.2.1; omega
  obtain ⟨s,hs,hi,hp',hg⟩ := extractPairs (S := X.system) (φ := φ) X.code Y.A (C.ρ,C.d)
    Y.remove sep 2 (by decide) l σ hp.le (by change (X.param σ).count _ = _; rw [hp]; exact size)
  have le : X.param s ≤ φ := by
    rw [← hp]
    exact (le_self_add).trans hp'.symm.le
  obtain ⟨r,hr,H,_⟩ := Y.remove s le hs.ge
  obtain ⟨hpr,hgr⟩ := H.member hr
  have hor : φ = X.param r + replicate C.m (C.ρ,C.d) := by
    exact hp.symm.trans (hp'.trans (by rw [hpr,add_assoc,← replicate_add,← size]; rfl))
  let D : Reduction Y σ := ⟨l,size,s,r,hs,hor,Y.first s le hs,hi⟩
  obtain ⟨τ,ht,hpt,hgt⟩ := interior D sep hc.1 l le_rfl
  have hk : 2*l = C.m - 2 := by omega
  rw [hk] at hpt
  have rest : PairRestriction X.system X.code D.r (Y.B ^ l)
      (JacquetBlocks.added C.ρ C.d (C.m-2)) :=
    of_single ht hpt (fun b e h => (hgt b e (by rw [hpt]; exact subset_add_left h)).2)
  refine ⟨D,⟨rfl,hr,H,of_single hi hp' hg,rest,?_,sep _⟩,τ,ht,?_,?_⟩
  · intro u
    change (Y.B ^ l) (single (X.code D.r) 1) u ≤ 1
    rw [ht,single_apply]
    split <;> decide
  · unfold StarChain.afterEven
    have eq := congrArg (fun z => z - replicate C.m (C.ρ,C.d)) hor
    rw [eq,add_tsub_cancel_right]
    exact hpt
  · intro b e h
    obtain ⟨hm,he⟩ := hgt b e h
    have mem : (b,e) ∈ X.system.param s := by rw [hpr]; exact subset_add_left hm
    exact he.trans ((hg b e mem).trans (hgr b e hm)).symm

end Langlands.Endoscopy.CoTempered
