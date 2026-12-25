import Langlands.Endoscopy.CoTempered.MixedComponentEndpointRow
import Langlands.Endoscopy.CoTempered.MixedInductionProof

/-! # Locating the constituent with the mixed quotient as first derivative -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered
open Langlands.Endoscopy.Classification ECR Packet MixedEndpoint MixedTable
open Multiset hiding map_zero map_add
open scoped Classical
universe t v k i g r o w
namespace MixedComponentEndpointRow

private theorem through {U : Type*} {z : U →₀ ℕ} {y : U} (P : Module.End ℕ (U →₀ ℕ))
    (h : P z y ≠ 0) : ∃ x, z x ≠ 0 ∧ P (atom x) y ≠ 0 := by
  rw [← Finsupp.sum_single z,Finsupp.sum,map_sum,Finsupp.finsetSum_apply] at h
  obtain ⟨x,hx,hn⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  refine ⟨x,Finsupp.mem_support_iff.mp hx,?_⟩
  intro he
  apply hn
  rw [← Finsupp.smul_single_one,map_smul,Finsupp.smul_apply]
  exact (congrArg (fun n : ℕ => z x • n) he).trans (smul_zero _)

private theorem mono {U : Type*} {z : U →₀ ℕ} {x : U} (P : Module.End ℕ (U →₀ ℕ))
    (hx : z x ≠ 0) : P (atom x) ≤ P z := by
  have h : atom x ≤ z := Finsupp.single_le_iff.mpr (Nat.one_le_iff_ne_zero.mpr hx)
  obtain ⟨z',hz⟩ := exists_add_of_le h
  rw [hz,map_add]
  exact le_self_add

variable {V : Type t} [Group V] [TopologicalSpace V] {K : Option (Quadratic V)}
    {B : PacketTable.{t,v,k,i,g,r,o} K} {W : Type w} [DecidableEq W]
    {T : JacquetTable B W} {A : MixedTail.Scope T.spectrum} {b : W} {d : ℕ}
    {Y : InitialBounded.Segment A.spectrum b d} {σ : A.spectrum.Rep} {q : TableIrr B}

private theorem forced (crit : T.system.Criterion) (hd : 2 ≤ d)
    (hl : d = 2 ∨ (b,d-2) ∈ σ.val.param T.L) (v : A.spectrum.Rep)
    (hp : v.val.param T.L = σ.val.param T.L + replicate 2 (b,d))
    (hg : ∀ c e, (c,e) ∈ σ.val.param T.L → v.val.gen T.L c e = σ.val.gen T.L c e)
    (h : T.system.deriv b d v.val ≠ none) :
    v.val.gen T.L b d = if d = 2 then 1 else σ.val.gen T.L b (d-2) := by
  have mem : (b,d) ∈ T.system.param v.val := by
    change (b,d) ∈ v.val.param T.L
    rw [hp]
    exact subset_add_right (by simp)
  have ne := mt (crit.deriv_eq_none_iff _ _ _ hd mem).mpr h
  split
  next eq =>
    subst d
    have sq : v.val.gen T.L b 2 ^ 2 = 1 := crit.gen_sq _ _ _ mem
    exact (sq_eq_one_iff.mp sq).resolve_right fun hn => ne (.inr ⟨rfl,hn⟩)
  next hn =>
    have ho := hl.resolve_left hn
    have he : (b,d-2) ∈ T.system.param v.val := by
      change (b,d-2) ∈ v.val.param T.L
      rw [hp]
      exact subset_add_left ho
    rw [← hg b (d-2) ho]
    exact of_not_not (fun hne => ne (.inl ⟨by omega,he,hne⟩))

private theorem select (D : Data T A b d Y σ q) (hd : 2 ≤ d)
    (hl : d = 2 ∨ (b,d-2) ∈ σ.val.param T.L) (crit : T.system.Criterion)
    (sep : ∀ ψ, SeparatesAt A.spectrum.system ψ) :
    ∃ v : A.spectrum.Rep, Y.A (atom σ.val.code) v.val.code ≠ 0 ∧
      v.val.param T.L = σ.val.param T.L + replicate 2 (b,d) ∧ T.system.deriv b d v.val = none := by
  obtain ⟨x,y,hxy,hx,hy⟩ := D.split
  have law := Y.source σ D.bound
  obtain ⟨s,hs,ps,gs⟩ := law x hx
  obtain ⟨t,ht,pt,gt⟩ := law y hy
  subst x y
  by_cases h : T.system.deriv b d s.val = none
  · exact ⟨s,hx,ps,h⟩
  by_cases h' : T.system.deriv b d t.val = none
  · exact ⟨t,hy,pt,h'⟩
  have eq := (forced crit hd hl s ps gs h).trans (forced crit hd hl t pt gt h').symm
  apply False.elim
  apply hxy
  apply congrArg A.spectrum.code
  apply sep _ s t ps pt
  intro c e hm
  rcases mem_add.mp hm with ho | hn
  · exact (gs c e ho).trans (gt c e ho).symm
  · obtain ⟨rfl,rfl⟩ := Prod.mk.inj (eq_of_mem_replicate hn)
    exact eq

private theorem first (D : Data T A b d Y σ q) (hd : 2 ≤ d) (ha : (b,d) ∉ σ.val.param T.L)
    (out : JacquetOccurrence.Outside T b σ.val) (v : A.spectrum.Rep)
    (hv : Y.A (atom σ.val.code) v.val.code ≠ 0)
    (hp : v.val.param T.L = σ.val.param T.L + replicate 2 (b,d))
    (hn : T.system.deriv b d v.val = none) :
    T.jac b d (atom v.val.code) = atom q ∧ T.jac b d (atom q) = 0 := by
  have count : (v.val.param T.L).count (b,d) = 2 := by
    rw [hp,count_add,count_replicate_self,count_eq_zero_of_notMem ha,zero_add]
  obtain ⟨Q⟩ := T.top v.val b d hd (count_pos.mp (Nat.zero_lt_two.trans_eq count.symm))
  have hz : (T.jac b d ^ 2) (atom v.val.code) = 0 := by
    have h := Q.none_iff.mp hn
    change (T.jac b d ^ (v.val.param T.L).count (b,d)) (atom v.val.code) = 0 at h
    rwa [count] at h
  obtain ⟨G,cusp⟩ := Y.cuspidal
  obtain ⟨y,hy⟩ := cusp.highest 1 v.val.code hz (by rw [pow_one]; exact Y.first v count) (by simp)
  rw [pow_one,Nat.factorial_one,one_smul] at hy
  change T.jac b d (atom v.val.code) = atom y at hy
  have ntemp : ¬temp y := by
    obtain ⟨z,he,j,hj⟩ := D.reciprocity _ hv _ hy
    rw [he]
    exact fun ht => hj (D.negative z ht j)
  have occurs : T.jac b d (Y.A (atom σ.val.code)) y ≠ 0 := by
    have h := mono (T.jac b d) hv y
    erw [hy,atom,Finsupp.single_eq_same] at h
    exact Nat.ne_of_gt h
  obtain ⟨D₀,h₀,t₀⟩ := D.base
  have full : T.jac b d (Y.A (atom σ.val.code)) = Y.A (T.jac b d (atom σ.val.code)) +
      (Y.L (atom σ.val.code) + Y.R (atom σ.val.code)) := Y.pair.full _
  have eq : y = q := by
    by_contra ne
    have zero : D₀ y = 0 := Classical.byContradiction fun h => ntemp (t₀ y h)
    have miss : T.jac b d (atom σ.val.code) = 0 := out d hd ha
    apply occurs
    erw [full,miss,map_zero,zero_add,D.opposite,h₀,Finsupp.add_apply,Finsupp.add_apply,
      atom,Finsupp.single_eq_of_ne ne,zero,zero_add,zero_add]
  rw [eq] at hy
  rw [sq,Module.End.mul_apply,hy] at hz
  exact ⟨hy,hz⟩

private theorem odd_support (prev : T.Previous) (hd : 2 ≤ d)
    (ht : ∀ ξ : TableOcc B, ξ.code.1 = q.1 ∨ 2 < (B.index ξ.code.1).degree → temp ξ.code) {z : TableIrr B →₀ ℕ}
    (hs : Pure (fun y => ∃ ξ : TableOcc B, ξ.code = y ∧ (ξ.param T.L).count (b,d) = 3) z)
    (whereAt : ∀ x, z x ≠ 0 → ∀ y, (T.jac b d ^ 2) (atom x) y ≠ 0 →
      y.1 = q.1 ∨ 2 < (B.index y.1).degree)
    (hz : (T.jac b d ^ 3) z = 0) : Pure temp ((T.jac b d ^ 2) z) := by
  intro y hy
  obtain ⟨x,hx,hxy⟩ := through _ hy
  obtain ⟨ξ,rfl,hξ⟩ := hs x hx
  have h₃ : (T.jac b d ^ 3) (atom ξ.code) = 0 := by
    ext u
    have h := mono (T.jac b d ^ 3) hx u
    rw [hz] at h
    exact Nat.eq_zero_of_le_zero h
  have cnt : (T.spectrum.param ξ).count (b,d) = 3 := hξ
  have odd : Odd ((T.spectrum.param ξ).count (b,d)) := ⟨1,cnt⟩
  have zero : T.spectrum.power b d ξ ((T.spectrum.param ξ).count (b,d)) = 0 := by
    rw [cnt]
    exact h₃
  obtain ⟨P⟩ := prev ξ b d hd odd zero
  have hpow := P.D.odd odd zero
  rw [P.lower,cnt] at hpow
  have eq : (T.jac b d ^ 2) (atom ξ.code) = Nat.factorial 2 • atom P.τ.code := hpow
  by_cases e : y = P.τ.code
  · rw [e]
    exact ht _ (whereAt _ hx _ (e ▸ hxy))
  · exact False.elim (hxy (by rw [eq,Finsupp.smul_apply,atom,Finsupp.single_eq_of_ne e,smul_zero]))

private theorem remainder (D : Data T A b d Y σ q) (hd : 2 ≤ d)
    (ha : (b,d) ∉ σ.val.param T.L) (prev : T.Previous) (ht : ∀ ξ : TableOcc B, ξ.code.1 = q.1 ∨ 2 < (B.index ξ.code.1).degree → temp ξ.code)
    (x : TableIrr B) (hx : Y.A (atom σ.val.code) x ≠ 0) :
    ∃ z : TableIrr B →₀ ℕ, Y.L (atom x) = atom (D.head x) + z ∧ Pure temp z ∧
      ((T.jac b d ^ 3) z = 0 → Pure temp ((T.jac b d ^ 2) z)) := by
  obtain ⟨_,z,hz,pure⟩ := D.standard x hx
  have loc (y) (hy : z y ≠ 0) := D.placement x hx y (by
    erw [hz,Finsupp.add_apply]
    exact Nat.ne_of_gt ((Nat.pos_of_ne_zero hy).trans_le (Nat.le_add_left _ _)))
  refine ⟨z,hz,?_,odd_support prev hd ht ?_ (fun u hu v hv => loc u hu v (.inr hv))⟩
  · intro y hy
    obtain ⟨ξ,rfl,_⟩ := pure y hy
    exact ht _ (loc _ hy _ (.inl rfl))
  · intro y hy
    obtain ⟨ξ,hξ,hp⟩ := pure y hy
    refine ⟨ξ,hξ,?_⟩
    rw [hp,count_add,count_add,count_replicate_self,count_eq_zero_of_notMem ha]
    have ne : d ≠ d-2 := by omega
    unfold JacquetBlocks.added
    split <;> simp [ne]

end MixedComponentEndpointRow
open MixedComponentEndpointRow

theorem mixedComponentEndpointRow : MixedComponentEndpointRowStatement.{t,v,k,i,g,r,o,w} := by
  intro V group top K B W dec T A b d Y σ q hd ha hl out crit prev ht sep D
  obtain ⟨v,hv,hp,hn⟩ := MixedComponentEndpointRow.select D hd hl crit sep
  obtain ⟨h₁,h₀⟩ := MixedComponentEndpointRow.first D hd ha out v hv hp hn
  have pos := (D.standard v.val.code hv).1
  refine ⟨v,hn,⟨{
    pair := Y.pair
    reduced := h₀
    inRow := hv
    previous := h₁
    commute := D.exchange
    residual := ?_
    inner := ?_
    head := D.head v.val.code
    positive := pos
    others := remainder D hd ha prev ht v.val.code hv
    unique := ?_ }⟩⟩
  · obtain ⟨z,hz,pure⟩ := D.base
    refine ⟨z,hz,?_⟩
    intro y hy
    obtain ⟨x,hx,hxy⟩ := through _ hy
    exact D.unitary x (pure x hx) y hxy
  · intro y hy
    obtain ⟨j,rfl⟩ := D.inner.support y hy
    obtain ⟨i,eq⟩ := (D.inner.onto.heads D.inner.distinct).1 j
    exact D.inner.positive i (D.inner.z j) eq
  · intro x hx h
    apply D.injective x _ hx hv
    obtain ⟨z,hz,pure,_⟩ := remainder D hd ha prev ht x hx
    by_contra ne
    apply pos
    apply pure
    erw [hz,Finsupp.add_apply,atom,Finsupp.single_eq_of_ne (Ne.symm ne),zero_add] at h
    exact h

end Langlands.Endoscopy.CoTempered
