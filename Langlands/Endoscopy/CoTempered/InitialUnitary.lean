import Langlands.Endoscopy.CoTempered.InitialReduction
import Langlands.Endoscopy.CoTempered.InitialExchange
import Langlands.Endoscopy.ECR.SplitUnitary

/-! # Exponent zero in the almost supercuspidal calculation -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered
open ECR Finsupp
open scoped Classical

universe w v u

/-- The decomposition over one residual member, opposite generator values,
and the two Jacquet lower bounds from reciprocity. -/
def InitialIsolatedSplit {W U : Type*} (S : DerivativeSystem W) (j : S.Rep ↪ U)
    (b : W) (F I : Module.End ℕ (U →₀ ℕ)) (t : S.Rep) : Prop :=
  ∃ x y, I (single (j t) 1) = single (j x) 1 + single (j y) 1 ∧
    S.gen x b 1 = -S.gen y b 1 ∧
    single (j t) 1 ≤ F (single (j x) 1) ∧ single (j t) 1 ≤ F (single (j y) 1)

variable {W : Type w} {U : Type u} {S : DerivativeSystem.{w,v} W} {j : S.Rep ↪ U}
    {b : W} {F I : Module.End ℕ (U →₀ ℕ)} {a : Equiv.Perm U}

/-- The two rank-one identities over a specified constituent of the induction. -/
theorem InitialRankOne.atMember (R : InitialRankOne S j a b F I) {t σ : S.Rep}
    (ht : InitialDiscrete S t) (hb : ∀ d, (b,d) ∉ S.param t)
    (hi : single (j σ) 1 ≤ I (single (j t) 1)) :
    InitialIsolatedSplit S j b F I t ∧
      single (j σ) 1 + single (a (j σ)) 1 = I (F (single (j σ) 1)) :=
  ⟨R.split t ht hb,R.alternating t ht hb σ hi⟩

/-- For the reduction it suffices to retain the positive ordinary coefficient. -/
theorem InitialZero.of_unitaryLine
    (L : UnitaryLine S j F I (Multiset.replicate 2 (b,1)) 2) : InitialZero S j F b := by
  intro σ _ _ _ k
  obtain ⟨r,m,hp,hg,_,hm,_,hJ,hz⟩ := UnitaryLine.selfDual b L σ
  rw [← hp] at hg
  refine ⟨r,k.factorial * m,?_,hg,Nat.mul_pos (Nat.factorial_pos _) hm,hJ,hz⟩
  rw [hp]
  exact Multiset.sub_add_cancel (Multiset.le_count_iff_replicate_le.mp (by omega))

/-- The removal clause follows from the unitary line. Splitting and the
alternating identity are separate inputs at an isolated discrete member. -/
theorem InitialRankOne.of_unitaryLine
    (L : UnitaryLine S j F I (Multiset.replicate 2 (b,1)) 2)
    (split : ∀ t, InitialDiscrete S t → (∀ d, (b,d) ∉ S.param t) →
      InitialIsolatedSplit S j b F I t)
    (alt : ∀ t, InitialDiscrete S t → (∀ d, (b,d) ∉ S.param t) →
      ∀ σ, single (j σ) 1 ≤ I (single (j t) 1) →
        single (j σ) 1 + single (a (j σ)) 1 = I (F (single (j σ) 1))) :
    InitialRankOne S j a b F I := by
  refine ⟨?_,split,alt⟩
  intro σ _ hpos he _ _
  obtain ⟨k,hk⟩ := he
  obtain ⟨t,hi,_⟩ := L.remove σ (Multiset.le_count_iff_replicate_le.mp (by omega))
  exact ⟨t,hi⟩

/-- The same split input gives opposite values and the two branch formulas
at all positive orders, conditional on the split derivative theorem. -/
theorem InitialIsolatedSplit.branches {t : S.Rep} (h : InitialIsolatedSplit S j b F I t)
    (hs : SplitUnitaryStatement.{w,v,u})
    (L : UnitaryLine S j F I (Multiset.replicate 2 (b,1)) 2)
    (R : ∀ s, PairRestriction S j s I (Multiset.replicate 2 (b,1)))
    (hv : ∀ s, (b,1) ∈ S.param s → S.gen s b 1 ^ 2 = 1)
    (ht : (b,1) ∉ S.param t) (l : ℕ) :
    ∃ x y σ τ, σ ≠ τ ∧ S.gen σ b 1 = -S.gen τ b 1 ∧
      (I ^ (l+1)) (single (j t) 1) = single (j σ) 1 + single (j τ) 1 ∧
      SplitUnitaryBranch S j F I b t x l σ ∧ SplitUnitaryBranch S j F I b t y l τ := by
  obtain ⟨x,y,hi,hg,hx,hy⟩ := h
  have hm (s) (ho : single (j s) 1 ≤ I (single (j t) 1)) : (b,1) ∈ S.param s := by
    rw [((R t).member ho).1]
    exact Multiset.subset_add_right (Multiset.mem_replicate.mpr ⟨by decide,rfl⟩)
  have mx := hm x (by rw [hi]; exact fun _ => Nat.le_add_right _ _)
  have my := hm y (by rw [hi]; exact fun _ => Nat.le_add_left _ _)
  have hne : x ≠ y := by
    rintro rfl
    have hn := hv x mx
    rw [CharZero.eq_neg_self_iff.mp hg] at hn
    norm_num at hn
  have hr : ¬Multiset.replicate 2 (b,1) ≤ S.param t :=
    fun he => ht (Multiset.subset_of_le he (Multiset.mem_replicate.mpr ⟨by decide,rfl⟩))
  obtain ⟨σ,τ,hn,hd,hσ,hτ,_⟩ := hs S j F I b L R t x y hr hne hi hx hy l
  exact ⟨x,y,σ,τ,hn,by rw [hσ.branch _ _ mx,hτ.branch _ _ my,hg],hd,hσ,hτ⟩

end Langlands.Endoscopy.CoTempered
