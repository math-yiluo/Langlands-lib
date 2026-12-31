import Langlands.Endoscopy.Classification.DiscreteLocalization
import Langlands.Endoscopy.Packet.ComponentProjection

/-! # From the connected component average to the full component average -/

noncomputable section
namespace Langlands.Endoscopy.Classification.Late
open Langlands.Global GlobalPacket Packet
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1400000
universe e u

variable {E : Type e} [Field E] [NumberField E] [CompactSpace (AdeleQuotient E)]
    {c : E ≃+* E} (s : Blocks c) (k : ECR.Kind)

/-- The translated connected sum with the same normalization as `Slice.scalar`. -/
def cosetValue (F : s.family.Full → ℂ) (t : s.family.Full) : ℂ :=
  letI := Fintype.ofFinite (components s k)
  Slice.scalar (s := s) (k := k) * ∑ z : components s k, F (t + z.val)

theorem cosetValue_add (F : s.family.Full → ℂ) (t a : s.family.Full)
    (ha : a ∈ components s k) : cosetValue s k F (t + a) = cosetValue s k F t := by
  let _ := Fintype.ofFinite (components s k)
  dsimp only [cosetValue]
  refine congrArg (HMul.hMul (Slice.scalar (s := s) (k := k))) ?_
  refine Fintype.sum_equiv (Equiv.addLeft (⟨a,ha⟩ : components s k)) _ _ fun z => ?_
  simp [add_assoc]

theorem sum_cosetValue [Fintype s.family.Full] (F : s.family.Full → ℂ) :
    ∑ t, cosetValue s k F t = (orbitCount s k : ℂ) * ∑ t, F t := by
  let _ := Fintype.ofFinite (components s k)
  have hn : (Fintype.card (components s k) : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  unfold cosetValue
  rw [← Finset.mul_sum, Finset.sum_comm]
  have hs (z : components s k) : ∑ t, F (t + z.val) = ∑ t, F t :=
    Equiv.sum_comp (Equiv.addRight z.val) F
  simp only [hs, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Slice.scalar,
    Nat.card_eq_fintype_card]
  rw [mul_assoc, ← mul_assoc (_ : ℂ)⁻¹, inv_mul_cancel₀ hn, one_mul]

/-- The same identity with `a = 0` also handles a single coset. -/
theorem full_average_iff [Fintype s.family.Full] (F : s.family.Full → ℂ) (a : s.family.Full)
    (cover : ∀ t, t ∈ components s k ∨ a + t ∈ components s k) (W : ℂ) :
    (orbitCount s k : ℂ) * ∑ t, F t = (Fintype.card s.family.Full : ℂ) * W ↔
      cosetValue s k F 0 + cosetValue s k F a = 2 * W := by
  let V := cosetValue s k F
  have pair (t : s.family.Full) : V t + V (a + t) = V 0 + V a := by
    rcases cover t with ht | ht
    · have h := cosetValue_add s k F 0 t ht
      rw [zero_add] at h
      exact congrArg₂ (· + ·) h (cosetValue_add s k F a t ht)
    · have h := cosetValue_add s k F a (a + t) ht
      have h' := cosetValue_add s k F 0 (a + t) ht
      have h2 : a + a = 0 := by
        rw [← two_smul (ZMod 2), show (2 : ZMod 2) = 0 from CharTwo.two_eq_zero, zero_smul]
      rw [← add_assoc, h2, zero_add] at h
      rw [zero_add] at h'
      exact (congrArg₂ (· + ·) h h').trans (add_comm _ _)
  have ht : ∑ t, V (a + t) = ∑ t, V t := Equiv.sum_comp (Equiv.addLeft a) V
  have hs := Finset.sum_congr (s₁ := Finset.univ) rfl (fun t _ => pair t)
  rw [Finset.sum_add_distrib, ht, ← two_mul, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul] at hs
  have hn : (Fintype.card s.family.Full : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  rw [← sum_cosetValue, ← mul_right_inj' (two_ne_zero : (2 : ℂ) ≠ 0), hs,
    mul_left_comm (2 : ℂ), mul_right_inj' hn]

private theorem bit (a : ZMod 2) : a = 0 ∨ a = 1 := by
  fin_cases a
  · exact .inl rfl
  · exact .inr rfl

theorem odd_cover (i : s.Index) (hi : Odd i.val.degree) (t : s.family.Full) :
    t ∈ components s .evenO ∨ s.family.gen i + t ∈ components s .evenO := by
  obtain ⟨x,rfl⟩ := s.family.centralRelations.mkQ_surjective t
  rcases bit (s.family.det x) with h | h
  · exact .inl ⟨x,h,rfl⟩
  · have he : s.family.det (e i) = 1 := by
      simp [GoodFamily.det, dimParity, e, Finset.sum_ite_eq', Blocks.family,
        ZMod.natCast_eq_one_iff_odd.mpr hi]
    exact .inr ⟨e i + x, show s.family.det (e i + x) = 0 by
      rw [map_add,he,h,CharTwo.add_self_eq_zero], map_add _ _ _⟩

variable {Q : Type u} (G : Index Q)

theorem odd_outside (deg : Parameter.GlobalGL.degree s.sum = G.degree) (hk : G.kind = .evenO)
    (i : s.Index) (hi : Odd i.val.degree) : s.family.gen i ∉ components s .evenO := by
  have he : Even (Parameter.GlobalGL.degree s.sum) := by
    rw [deg]
    cases G <;> simp [Index.kind, Index.degree] at hk ⊢
  have hz : s.family.det (z s.Index) = 0 := s.det_z.trans (ZMod.natCast_eq_zero_iff_even.mpr he)
  rintro ⟨x,hx,heq⟩
  have h := congrArg (s.family.evenDet hz) heq
  change s.family.det x = s.family.det (e i) at h
  have h1 : s.family.det (e i) = 1 := by
    simp [GoodFamily.det, dimParity, e, Finset.sum_ite_eq', Blocks.family,
      ZMod.natCast_eq_one_iff_odd.mpr hi]
  exact zero_ne_one ((show s.family.det x = 0 from hx).symm.trans (h.trans h1))

theorem components_full (deg : Parameter.GlobalGL.degree s.sum = G.degree)
    (he : G.kind = .evenO → ∀ i : s.Index, Even i.val.degree) (t : s.family.Full) :
    t ∈ components s G.kind := by
  obtain ⟨x,rfl⟩ := s.family.centralRelations.mkQ_surjective t
  cases hk : G.kind with
  | oddSO | unitary => exact Submodule.mem_top
  | symplectic =>
    have ho : Odd (Parameter.GlobalGL.degree s.sum) := by
      rw [deg]
      cases G <;> simp [Index.kind, Index.degree] at hk ⊢
    have hz := s.det_z.trans (ZMod.natCast_eq_one_iff_odd.mpr ho)
    rcases bit (s.family.det x) with h | h
    · exact ⟨x,h,rfl⟩
    · exact ⟨x + z s.Index, show s.family.det (x + z s.Index) = 0 by
        rw [map_add,h,hz,CharTwo.add_self_eq_zero], by rw [map_add,s.family.central_zero,add_zero]⟩
  | evenO =>
    have hdim (i : s.Index) : (s.family.dim i : ZMod 2) = 0 :=
      ZMod.natCast_eq_zero_iff_even.mpr (he hk i)
    exact ⟨x, show s.family.det x = 0 by simp [GoodFamily.det,dimParity,hdim], rfl⟩

/-- Compare the connected value `V` with the proposed full spectral value `W`.
Only an even orthogonal parameter with an odd block needs another coset. -/
def Completes (F : s.family.Full → ℂ) (V W : ℂ) : Prop :=
  if G.kind = .evenO ∧ ∃ i : s.Index, Odd i.val.degree then
    ∃ i : s.Index, Odd i.val.degree ∧ V + cosetValue s G.kind F (s.family.gen i) = 2 * W
  else V = W

theorem completes_iff [Fintype s.family.Full] (deg : Parameter.GlobalGL.degree s.sum = G.degree)
    (F : s.family.Full → ℂ) {V W : ℂ} (hv : V = cosetValue s G.kind F 0) :
    Completes s G F V W ↔
      (orbitCount s G.kind : ℂ) * ∑ t, F t = (Fintype.card s.family.Full : ℂ) * W := by
  subst V
  unfold Completes
  split
  · next h =>
    obtain ⟨hk,i,hi⟩ := h
    have cover (j : s.Index) (hj : Odd j.val.degree) :
        ∀ t, t ∈ components s G.kind ∨ s.family.gen j + t ∈ components s G.kind := by
      rw [hk]
      exact odd_cover s j hj
    constructor
    · rintro ⟨j,hj,he⟩
      exact (full_average_iff s G.kind F _ (cover j hj) W).mpr he
    · exact fun he => ⟨i,hi,(full_average_iff s G.kind F _ (cover i hi) W).mp he⟩
  · next h =>
    have he : G.kind = .evenO → ∀ i : s.Index, Even i.val.degree :=
      fun hk i => Nat.not_odd_iff_even.mp fun hi => h ⟨hk,i,hi⟩
    rw [full_average_iff s G.kind F 0 (fun t => .inl (components_full s G deg he t)) W,
      ← two_mul, mul_right_inj' (two_ne_zero : (2 : ℂ) ≠ 0)]

end Langlands.Endoscopy.Classification.Late
