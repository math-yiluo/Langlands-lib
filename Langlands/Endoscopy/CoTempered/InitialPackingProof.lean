import Langlands.Endoscopy.CoTempered.InitialPacking

noncomputable section
set_option maxHeartbeats 1200000
namespace Langlands.Endoscopy.CoTempered
open Langlands.Endoscopy.Classification Parameter ECR ECR.NegativePacking Finsupp InitialLanglands
open scoped Classical

universe g r i o w t v k l
namespace InitialPacking

private theorem one_column {U : Type*} {F : Module.End ℕ (U →₀ ℕ)} {q p : U} {n m : ℕ}
    (hn : 0 < n) (hm : 0 < m) (h : F (single q n) = single p m) :
    F (single q 1) p ≠ 0 ∧ F (single q 1) = single p (F (single q 1) p) := by
  rw [← Finsupp.smul_single_one q n, map_smul] at h
  have eval (x) := DFunLike.congr_fun h x
  simp only [Finsupp.smul_apply,smul_eq_mul] at eval
  constructor
  · intro h0
    have he := eval p
    rw [h0,mul_zero,single_eq_same] at he
    exact hm.ne he
  · ext x
    by_cases he : x = p
    · rw [he,single_eq_same]
    rw [single_eq_of_ne he]
    exact (mul_eq_zero.mp ((eval x).trans (single_eq_of_ne he))).resolve_left hn.ne'

private theorem power_support {U : Type*} {R : Type*} (j : R → U)
    {F : Module.End ℕ (U →₀ ℕ)}
    (h : ∀ s x, F (single (j s) 1) x ≠ 0 → ∃ t, j t = x)
    (k : ℕ) (s : R) (x : U) (hx : (F ^ k) (single (j s) 1) x ≠ 0) : ∃ t, j t = x := by
  induction k generalizing x with
  | zero =>
    rw [pow_zero,Module.End.one_apply] at hx
    exact ⟨s, Classical.byContradiction fun he => hx (single_eq_of_ne (Ne.symm he))⟩
  | succ k ih =>
    rw [pow_succ',Module.End.mul_apply] at hx
    by_contra hn
    apply hx
    let v := (F ^ k) (single (j s) 1)
    change F v x = 0
    rw [← Finsupp.sum_single v, Finsupp.sum, map_sum, Finsupp.finsetSum_apply]
    apply Finset.sum_eq_zero
    intro p hp
    obtain ⟨r,hr⟩ := ih p (mem_support_iff.mp hp)
    have hz : F (single p 1) x = 0 := by
      by_contra he
      exact hn (h r x (hr.symm ▸ he))
    rw [← Finsupp.smul_single_one, map_smul, Finsupp.smul_apply, hz, smul_zero]

open JacquetOccurrence in
private theorem packed {k y : ℕ}
    (dec : ∀ j, j < y → orders k y (j+1) ≤ orders k y j) :
    (0 < y → 0 < k) ∧ negativeSegments id y (orders k y) = endpoints k y := by
  have next (i : ℕ) (hi : 0 < i) (hy : i ≤ y) : orders k y i = 1 := by
    simp [orders,hi.ne',hy]
  have start (hy : 0 < y) : 0 < k := by
    have h := dec 0 hy
    rw [next 1 Nat.one_pos hy] at h
    exact h
  refine ⟨start,?_⟩
  have stop : orders k y (y+1) = 0 := by simp [orders]
  by_cases hy : 0 < y
  · have pos (i : ℕ) (hi : i ≤ y) : 0 < orders k y i := by
      rcases Nat.eq_zero_or_pos i with rfl | h
      · exact start hy
      · rw [next i h hi]; exact Nat.one_pos
    have H : NegativeStringResult id y (orders k y)
        (negativeSegments id y (orders k y)) 0 () () :=
      ⟨pos, stop, dec, rfl, (zero_add _).symm⟩
    rw [H.one_after_first next, zero_add, endpoints, ite_eq_left hy]
    rfl
  · have hy' : y = 0 := by omega
    rw [negativeSegments_last _ _ _ stop, hy']
    simp [shorterSegments,endpoints,orders]

variable {W : Type w} {V : Type t} [Group V] [TopologicalSpace V]
  {K : Option (Quadratic V)} {B : PacketTable.{t,v,k,i,g,max g r,o} K}
  {Λ : Type l} {S : StandardModules.{g,max g r,l} Λ} {f : Λ → W}
  {N : W → ℕ → Module.End ℕ (TableIrr B →₀ ℕ)} {I : W → Module.End ℕ (TableIrr B →₀ ℕ)}
  {b : W} {k y : ℕ} {M : HalfMultisegment Λ}

private theorem select {G : LocalGroup.{g}} {P : SmoothRep.{0,g,max g r} ℂ G.X}
    {J : TableIrr B →₀ ℕ} (H : Ordered S f G P J b y M)
    (π : G.Irr.{g,max g r}) (u : (G.model π).representation.IntertwiningMap P.representation)
    (hu : Function.Injective u) :
    ∃ x : TableIrr B, J x ≠ 0 ∧ S.Embeds (H := G) (K := B.Y.group x.1) π H.M' x.2 := by
  let _ : (G.model π).representation.IsIrreducible := π.val.exists_eq.choose_spec.choose
  let _ : Nontrivial (G.model π) := IsSimpleModule.nontrivial (MonoidAlgebra ℂ G.X)
    (G.model π).representation.asModule
  obtain ⟨z,hz⟩ := exists_ne (0 : G.model π)
  have hit : ∃ j, (H.maps j).comp u ≠ 0 := by
    by_contra! hall
    apply hz
    apply hu
    rw [map_zero]
    exact H.separate _ (fun j => DFunLike.congr_fun (hall j) z)
  obtain ⟨j,hj⟩ := hit
  exact ⟨H.x j,H.hit j,H.L j,H.sorted j,(H.maps j).comp u,
    (Representation.IsIrreducible.injective_or_eq_zero _).resolve_right hj⟩

variable [dec : DecidableEq W] {T : JacquetTable B W} {A : Equiv.Perm (TableIrr B)}

private theorem vanishing {σ : TableOcc B} (hs : InitialReduced T.system σ)
    (ho : JacquetOccurrence.Outside T b σ)
    (mult : ∀ d, 2 ≤ d → ∀ p, T.jac b d (single σ.code 1) p =
      N b d (single (A σ.code) 1) (A p))
    (d : ℕ) (hd : 2 ≤ d) : N b d (single (A σ.code) 1) = 0 := by
  have hz : T.jac b d (single σ.code 1) = 0 := by
    by_cases hm : (b,d) ∈ T.system.param σ
    · obtain ⟨hc,hder⟩ := hs b d hd hm
      obtain ⟨D⟩ := T.top σ b d hd hm
      have hone : (T.spectrum.param σ).count (b,d) = 1 := by
        have he : dec = Classical.typeDecidableEq W := Subsingleton.elim _ _
        subst dec
        exact le_antisymm hc (Multiset.count_pos.mpr hm)
      have he : T.spectrum.power b d σ ((T.spectrum.param σ).count (b,d)) = 0 :=
        D.none_iff.mp hder
      rw [hone] at he
      exact (congrArg (fun F : Module.End ℕ (TableIrr B →₀ ℕ) => F (single σ.code 1))
        (pow_one (T.jac b d))).symm.trans he
    · exact ho d hd hm
  ext x
  obtain ⟨p,rfl⟩ := A.surjective x
  rw [← mult d hd, hz]
  rfl

omit dec in
private theorem embedding {q p : TableIrr B}
    (proj : JacquetProjectionStatement.{g,r,max (g+1) (r+1) v})
    (H : Models S f N I q p b k y)
    (van : ∀ d, 2 ≤ d → N b d (single q 1) = 0)
    (hpos : ascentJacquet N b k y (single q 1) p ≠ 0)
    (he : ascentJacquet N b k y (single q 1) =
      single p (ascentJacquet N b k y (single q 1) p)) :
    (0 < y → 0 < k) ∧
    ∃ u : ((B.Y.group q.1).model q.2).representation.IntertwiningMap
      (H.D (endpoints k y) []).representation, Function.Injective u := by
  let := LocalGroup.isNonarchimedean (B.Y.group q.1)
  have start := proj q.2 _ p _ H.project _ (Nat.pos_of_ne_zero hpos) he
  have stop : JacquetOccurrence.orders k y (y+1) = 0 := by simp [JacquetOccurrence.orders]
  have maximal (i t) : ¬ Occurs q.2 (H.D 0 ((i+1,i+1) :: t)) :=
    fun h => H.leading i t h (van _ (by omega))
  obtain ⟨hd,h⟩ := H.exchange.embedding stop maximal start
  obtain ⟨hk,hpacked⟩ := packed hd
  rw [hpacked] at h
  exact ⟨hk,h⟩

/-- The reconstruction at a single pair of occurrences `σ, τ`. It uses the
models for `A σ.code` and `A τ.code`, the Jacquet hypotheses at `σ` alone and
the given standard data `(M,t)` of `A τ.code`. The enlarged multisegment `M'`
gives an opposite embedding of `A σ.code` whose good tempered endpoint lies in
the support of `I_b^c [t]`. -/
theorem rebuild {σ τ : TableOcc B} (hs : InitialReduced T.system σ)
    (proj : JacquetProjectionStatement.{g,r,max (g+1) (r+1) v})
    (C : Comparison S f B) (absent : JacquetOccurrence.Outside T b σ)
    (mult : ∀ d, 2 ≤ d → ∀ p, T.jac b d (single σ.code 1) p =
      N b d (single (A σ.code) 1) (A p))
    (pair : ∀ t, PairRestriction T.system T.spectrum.code t (I b) (Multiset.replicate 2 (b,1)))
    (P : Models S f N I (A σ.code) (A τ.code) b k y)
    (hpos : ascentJacquet N b k y (single (A σ.code) 1) (A τ.code) ≠ 0)
    (he : ascentJacquet N b k y (single (A σ.code) 1) =
      single (A τ.code) (ascentJacquet N b k y (single (A σ.code) 1) (A τ.code)))
    (t : TableOcc B) (hM : Standard S (A τ.code) M t.code) :
    ∃ (M' : HalfMultisegment Λ) (t' : TableOcc B), Insert f b y M M' ∧
      S.Embeds (H := B.Y.group (A σ.code).1) (K := B.Y.group t'.code.1)
        (A σ.code).2 M' t'.code.2 ∧
      ((I b ^ (k - if 0 < y then 1 else 0)) (single t.code 1)) t'.code ≠ 0 := by
  have van := vanishing hs absent mult
  obtain ⟨hk,u,hu⟩ := embedding proj P van hpos he
  obtain ⟨R⟩ := P.order hk M t hM (C.sub _ M t hM)
  obtain ⟨x,hx,hx'⟩ := select R _ u hu
  have closed (s : TableOcc B) (z : TableIrr B) (hz : I b (single s.code 1) z ≠ 0) :
      ∃ r : TableOcc B, r.code = z := by
    obtain ⟨r,hr,_⟩ := pair s z hz
    exact ⟨r,hr⟩
  obtain ⟨t',rfl⟩ := power_support TableOcc.code closed _ t x hx
  exact ⟨R.M',t',R.insert,hx',hx⟩

end InitialPacking

open InitialPacking

theorem initialPacking : InitialPackingStatement.{g,r,i,o,w,t,v,k,l} := by
  intro W _ V _ _ K B Λ S f T A N I proj C sup fix mult H
  refine ⟨sup,fix,mult,?_⟩
  intro σ τ b k y n m hs ht hb odd hcount hn hm stop h M t hM
  obtain ⟨hpos,he⟩ := one_column hn hm h
  by_cases hlen : 0 < k + y
  · obtain ⟨P⟩ := H.models σ τ b k y hs ht hb odd hcount hlen stop hpos
    exact InitialPacking.rebuild (τ := τ) hs proj C (H.absent σ hs b)
      (fun d hd => mult b d hd σ.code) (H.pair σ b hb) P hpos he t hM
  · have hk : k = 0 := by omega
    have hy : y = 0 := by omega
    subst k y
    rw [ascentJacquet,pow_zero,Module.End.one_apply] at hpos
    have hqp : A σ.code = A τ.code := by
      by_contra hne
      exact hpos (single_eq_of_ne (Ne.symm hne))
    refine ⟨M,t,by simp [InitialLanglands.Insert],?_,by simp⟩
    rw [hqp]
    exact C.sub _ M t hM

end Langlands.Endoscopy.CoTempered
