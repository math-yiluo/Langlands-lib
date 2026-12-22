import Langlands.Endoscopy.Rigid.TateNakayamaStatement
import Langlands.Endoscopy.Rigid.LevelProjSurjectiveProof

/-! # Surjectivity of the projections `u → u_{E/F,n}` -/

noncomputable section

namespace Langlands.Endoscopy.Rigid.LevelSurjective

open _root_.CategoryTheory

universe u

variable {F K : Type u} [Field F] [Field K] [Algebra F K]

namespace Level

theorem refl (i : Level F K) : i ≤ i := ⟨le_rfl, dvd_rfl⟩

theorem trans {i j k : Level F K} (h₁ : i ≤ j) (h₂ : j ≤ k) : i ≤ k :=
  ⟨h₂.1.trans h₁.1, h₁.2.trans h₂.2⟩

end Level

variable [IsGalois F K]

omit [IsGalois F K] in
theorem quotMap_quotMap {i j k : Level F K} (h₁ : i ≤ j) (h₂ : j ≤ k) (c : k.Quot) :
    quotMap h₁ (quotMap h₂ c) = quotMap (Level.trans h₁ h₂) c := by
  induction c using QuotientGroup.induction_on with
  | H τ => rfl

omit [IsGalois F K] in
theorem quotMap_refl (i : Level F K) (a : i.Quot) : quotMap (Level.refl i) a = a := by
  induction a using QuotientGroup.induction_on with
  | H τ => rfl

theorem transitionMaps_refl (i : Level F K) (f : LevelMaps i) :
    transitionMaps (Level.refl i) f = f := by
  funext a
  rw [transitionMaps_apply]
  have hf : fibre (Level.refl i) a = {a} := by
    ext b
    rw [mem_fibre, quotMap_refl, Finset.mem_singleton]
  rw [hf, Finset.prod_singleton, Nat.div_self i.order.pos, pow_one]

theorem transitionMaps_trans {i j k : Level F K} (h₁ : i ≤ j) (h₂ : j ≤ k) (f : LevelMaps k) :
    transitionMaps h₁ (transitionMaps h₂ f) = transitionMaps (Level.trans h₁ h₂) f := by
  classical
  funext a
  simp only [transitionMaps_apply, ← Finset.prod_pow, ← pow_mul]
  have he : (k.order : ℕ) / j.order * ((j.order : ℕ) / i.order) = (k.order : ℕ) / i.order := by
    obtain ⟨s, hs⟩ := h₂.2
    obtain ⟨t, ht⟩ := h₁.2
    rw [hs, Nat.mul_div_cancel_left _ j.order.pos, ht, Nat.mul_div_cancel_left _ i.order.pos,
      mul_assoc, Nat.mul_div_cancel_left _ i.order.pos, mul_comm]
  rw [← Finset.prod_fiberwise_of_maps_to (s := fibre (Level.trans h₁ h₂) a)
    (t := fibre h₁ a) (g := quotMap h₂) (fun c hc => by
      rw [mem_fibre] at hc ⊢
      rw [quotMap_quotMap, hc])]
  refine Finset.prod_congr rfl fun b hb => ?_
  rw [he]
  refine Finset.prod_congr ?_ fun _ _ => rfl
  ext c
  rw [Finset.mem_filter, mem_fibre, mem_fibre]
  rw [mem_fibre] at hb
  constructor
  · intro hc
    exact ⟨by rw [← quotMap_quotMap h₁ h₂, hc, hb], hc⟩
  · exact fun hc => hc.2

theorem transitionU_refl (i : Level F K) (x : LevelU i) : transitionU (Level.refl i) x = x := by
  induction x using QuotientGroup.induction_on with
  | H f => exact congrArg QuotientGroup.mk (Subtype.ext (transitionMaps_refl i f.val))

theorem transitionU_trans {i j k : Level F K} (h₁ : i ≤ j) (h₂ : j ≤ k) (x : LevelU k) :
    transitionU h₁ (transitionU h₂ x) = transitionU (Level.trans h₁ h₂) x := by
  induction x using QuotientGroup.induction_on with
  | H f => exact congrArg QuotientGroup.mk (Subtype.ext (transitionMaps_trans h₁ h₂ f.val))

/-- The transition maps `R_{E'/F}[m](K) → R_{E/F}[n](K)` are surjective: over a separably
closed field of characteristic zero every `n`-th root of unity has an `m/n`-th root, which is an
`m`-th root of unity. -/
theorem transitionR_surjective [IsSepClosed K] [CharZero K] {i j : Level F K} (h : i ≤ j) :
    Function.Surjective (transitionR h) := by
  classical
  intro f
  set e := (j.order : ℕ) / i.order with he_def
  have hm : (j.order : ℕ) = i.order * e := (Nat.mul_div_cancel' h.2).symm
  have he0 : e ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at hm
    exact j.order.ne_zero hm
  have : NeZero (e : K) := ⟨Nat.cast_ne_zero.mpr he0⟩
  have hroot : ∀ a : i.Quot, ∃ r : Kˣ, r ^ e = f.val a := by
    intro a
    obtain ⟨z, hz⟩ := IsSepClosed.exists_pow_nat_eq ((f.val a : Kˣ) : K) e
    have hz0 : z ≠ 0 := by
      rintro rfl
      rw [zero_pow he0] at hz
      exact (f.val a).ne_zero hz.symm
    exact ⟨Units.mk0 z hz0, Units.ext (by rw [Units.val_pow_eq_pow_val, Units.val_mk0, hz])⟩
  choose r hr using hroot
  let s : i.Quot → j.Quot := fun a => (QuotientGroup.mk (Quotient.out a) : j.Quot)
  have hs : ∀ a, quotMap h (s a) = a := fun a => QuotientGroup.out_eq' a
  let g : LevelMaps j := fun b => if b = s (quotMap h b) then r (quotMap h b) else 1
  have hg : g ∈ levelR j := by
    intro b
    change (if b = s (quotMap h b) then r (quotMap h b) else 1) ^ (j.order : ℕ) = 1
    split_ifs
    · rw [hm, mul_comm, pow_mul, hr, f.property]
    · exact one_pow _
  refine ⟨⟨g, hg⟩, Subtype.ext (funext fun a => ?_)⟩
  change ∏ b ∈ fibre h a, g b ^ e = f.val a
  rw [Finset.prod_eq_single (s a)]
  · change (if s a = s (quotMap h (s a)) then r (quotMap h (s a)) else 1) ^ e = f.val a
    simp [hs, hr]
  · intro b hb hne
    rw [mem_fibre] at hb
    change (if b = s (quotMap h b) then r (quotMap h b) else 1) ^ e = 1
    simp [hb, hne]
  · intro hn
    exact absurd ((mem_fibre h a (s a)).mpr (hs a)) hn

theorem transitionU_surjective [IsSepClosed K] [CharZero K] {i j : Level F K} (h : i ≤ j) :
    Function.Surjective (transitionU h) := by
  intro x
  induction x using QuotientGroup.induction_on with
  | H f =>
    obtain ⟨g, rfl⟩ := transitionR_surjective h f
    exact ⟨QuotientGroup.mk g, rfl⟩

instance (j : (Level F K)ᵒᵖ) : Finite ((levelSystem F K).obj j) :=
  inferInstanceAs (Finite (LevelU j.unop))

instance (j : (Level F K)ᵒᵖ) : Nonempty ((levelSystem F K).obj j) := ⟨(1 : LevelU j.unop)⟩

/-- Every element of a finite level `u_{E/F,n}(K)` lifts to `u(K)`: `u(K)` is the limit of an
inverse system of finite nonempty sets with surjective transition maps. -/
theorem levelProj_surjective [IsSepClosed K] [CharZero K] (i : Level F K) :
    Function.Surjective (levelProj (F := F) (K := K) i) := by
  intro x
  obtain ⟨s, hs⟩ := _root_.CategoryTheory.Functor.eval_section_surjective_of_surjective
    (levelSystem F K) (fun _ _ _ => transitionU_surjective _) (Opposite.op i) x
  exact ⟨⟨fun j => s.val (Opposite.op j), fun j k h => s.property (homOfLE h).op⟩, hs⟩

end Langlands.Endoscopy.Rigid.LevelSurjective
