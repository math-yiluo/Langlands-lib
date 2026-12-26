import Langlands.Endoscopy.CoTempered.InitialNested
import Langlands.Endoscopy.CoTempered.InitialRecoveryProof
import Langlands.Endoscopy.CoTempered.InitialPackingProof
import Langlands.Endoscopy.CoTempered.InitialLanglandsProof

/-! # Common endpoint by descent on the number of parameter blocks -/

noncomputable section
set_option maxHeartbeats 1200000
namespace Langlands.Endoscopy.CoTempered
open Langlands.Endoscopy.Classification Parameter ECR Finsupp InitialLanglands
open scoped Classical

universe g r i o w t v k l
namespace InitialNested

private theorem shorter {X : Type*} [DecidableEq X] {x : X} {M L P : Multiset X}
    (e : M + L = P) (h : M.count x ≤ 1) (h' : 2 ≤ P.count x) : M.card < P.card := by
  have hl : L ≠ 0 := by
    rintro rfl
    rw [add_zero] at e
    rw [e] at h
    omega
  rw [← e,Multiset.card_add]
  exact Nat.lt_add_of_pos_right (Multiset.card_pos.mpr hl)

private theorem descend {W U : Type*} {X : DerivativeSystem W} {j : X.Rep ↪ U}
    {A : Equiv.Perm U} {D N : W → ℕ → Module.End ℕ (U →₀ ℕ)}
    (crit : X.Criterion)
    (full : ∀ σ τ b d, 3 ≤ d → (X.param σ).count (b,d) = 1 → X.deriv b d σ = some τ →
      D b d (single (j σ) 1) = single (j τ) 1)
    {σ : X.Rep} (hr : InitialReduced X σ)
    (odd : ∀ b d, (b,1) ∈ X.param σ → (b,d) ∈ X.param σ → Odd d)
    {b : W} (hc : 2 ≤ (X.param σ).count (b,1)) (hz : InitialZero X j (D b 1) b)
    (tr : ∀ d, 1 ≤ d → AubertDerivative A (D b d) (N b d)) :
    ∃ τ k y m, InitialReduced X τ ∧ (X.param τ).card < (X.param σ).card ∧
      (X.param τ).count (b,1) ≤ 1 ∧ 0 < k + y ∧ 0 < m ∧
      (N b 1 ^ (k+1)) (single (A (j σ)) 1) = 0 ∧
      ascentJacquet N b k y (single (A (j σ)) 1) = single (A (j τ)) m := by
  have hb : (b,1) ∈ X.param σ := Multiset.count_pos.mp (by omega)
  obtain ⟨τ,m,hm,hJ,loss,_,hone,ht⟩ := initialReduction X j D crit full σ [b] (by simp)
    (by simpa using hb) (by simpa using hz) odd hr
  have equiv := Recovery.transport (D := D) (D' := N) (a := A) (φ := X.param σ) [b]
    (by simpa using tr) (single (j σ) 1)
  rw [hJ,aubertAction_single,aubertAction_single,initialProcess,initialProcess,mul_one] at equiv
  have h1 := hone b (by simp)
  obtain ⟨_,_,_,_,_,_,stop⟩ := hz σ hr hb (fun d => odd b d hb)
  refine ⟨τ,(X.param σ).count (b,1) / 2,initialHeight (X.param σ) b,m,ht,
    shorter loss h1 hc,h1,by omega,hm,?_,equiv.symm⟩
  exact ((tr 1 le_rfl).power_zero_iff _ _).mp stop

variable {W : Type w} {V : Type t} [Group V] [TopologicalSpace V]
  {K : Option (Quadratic V)} {B : PacketTable.{t,v,k,i,g,max g r,o} K}
  {Λ : Type l} {S : StandardModules.{g,max g r,l} Λ} {f : Λ → W}

/-- A single insertion preserves the common endpoint, including the empty
insertion for height zero. -/
theorem insert {b : W} {y : ℕ} {M P : HalfMultisegment Λ} (hi : InitialLanglands.Insert f b y M P)
    (h : Nested M) : Nested P := by
  unfold InitialLanglands.Insert at hi
  split at hi
  · obtain ⟨ρ,_,rfl⟩ := hi
    intro s hs
    rcases Multiset.mem_cons.mp hs with rfl|hs
    · change (y : ℤ) + 1 = ((y + 1 : ℕ) : ℤ)
      omega
    exact h s hs
  · exact hi.symm ▸ h

private theorem empty (C : Comparison S f B) (x : TableOcc B) : At S x.code := by
  intro M t hM
  have h := (compare C hM (C.trivial x)).1
  simp [h,Nested]

end InitialNested

open InitialNested

/-- Conditional common endpoint of the positive segments at reduced occurrences,
by strong induction on the number of parameter blocks. -/
theorem initialNested : InitialNestedStatement.{g,r,i,o,w,t,v,k,l} := by
  intro W dec V _ _ K B Λ S f T A N I proj C sup fix mult H
  have hdec : dec = Classical.typeDecidableEq W := Subsingleton.elim _ _
  subst dec
  have full (σ τ : TableOcc B) (b : W) (d : ℕ) (_hd : 3 ≤ d)
      (hc : (T.system.param σ).count (b,d) = 1) (hd : T.system.deriv b d σ = some τ) :
      T.jac b d (single σ.code 1) = single τ.code 1 := by
    change T.spectrum.single b d σ ((T.system.param σ).count (b,d)) = some τ at hd
    rw [hc] at hd
    have he := (T.spectrum.single_eq_some_iff b d σ 1 τ).mp hd
    change (T.jac b d ^ (1 : ℕ)) (single σ.code 1) = single τ.code 1 at he
    rw [pow_one] at he
    exact he
  have all (σ : TableOcc B) (hs : InitialReduced T.system σ) : At S (A σ.code) := by
    generalize hn : (T.system.param σ).card = n
    induction n using Nat.strong_induction_on generalizing σ with
    | h n ih =>
      by_cases hd : ∀ b, (T.system.param σ).count (b,1) ≤ 1
      · rw [fix σ ⟨hd,hs⟩]
        exact InitialNested.empty C σ
      push Not at hd
      obtain ⟨b,hc⟩ := hd
      have hb : (b,1) ∈ T.system.param σ := Multiset.count_pos.mp (by omega)
      obtain ⟨hz,htr⟩ := H.strip σ hs b hc
      have tr (d : ℕ) (hd : 1 ≤ d) : AubertDerivative A (T.jac b d) (N b d) := by
        rcases hd.eq_or_lt with rfl | hd
        · exact htr
        exact AubertDerivative.of_multiplicity (mult b d hd)
      obtain ⟨τ,k,y,m,ht,hl,h1,hlen,hm,stop,hJ⟩ :=
        @InitialNested.descend W (TableIrr B) T.system T.spectrum.code A T.jac N H.criterion
          (fun s t c d h h' e => full s t c d h h' e) σ hs (H.odd σ hs) b hc hz tr
      change TableOcc B at τ
      change ascentJacquet N b k y (single (A σ.code) 1) = single (A τ.code) m at hJ
      have ht' := ih _ (hl.trans_eq hn) τ ht rfl
      have pos : ascentJacquet N b k y (single (A σ.code) 1) (A τ.code) ≠ 0 := by
        rw [hJ,single_eq_same]
        exact hm.ne'
      obtain ⟨P⟩ := H.models σ τ b k y hs ht hb (fun d => H.odd σ hs b d hb) h1 hlen stop pos ht'
      obtain ⟨M,t,hM⟩ := sup τ
      obtain ⟨M',t',hi,he,_⟩ := InitialPacking.rebuild (τ := τ) hs proj C (H.absent σ hs b)
        (fun d hd => mult b d hd σ.code) (H.pair σ b hb) P pos (by rw [hJ,single_eq_same]) t hM
      have hm' := C.ag _ M' t' (insert_map hi hM.1).1 he
      intro R u hu
      rw [(InitialLanglands.compare C hu hm').1]
      exact InitialNested.insert hi (ht' M t hM)
  exact ⟨all,H.absent,H.pair,fun σ τ b k y hs ht hb ho hc hlen hz hJ =>
    H.models σ τ b k y hs ht hb ho hc hlen hz hJ (all τ ht)⟩

end Langlands.Endoscopy.CoTempered
