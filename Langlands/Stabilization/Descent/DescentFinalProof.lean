import Langlands.Stabilization.Descent.DescentFinal

/-! # Proof of the rational sum calculation in VII.8.4 -/

noncomputable section
namespace Langlands.Stabilization.Descent

open Field Global StableParameters Endoscopy.TwistedConjugacy Filter DescentFinal
open scoped Classical

private lemma sum_classes {ι κ : Type} [Fintype ι] [DecidableEq κ] (g : ι → κ) (n : ℕ) (hn : n ≠ 0)
    (b : κ → ℂ) (a : ι → ℂ)
    (ha : ∀ i, (Nat.card {j // g j = g i} : ℂ) * a i = (n : ℂ) * b (g i)) :
    (n : ℂ)⁻¹ * ∑ i, a i = ∑ c ∈ Finset.univ.image g, b c := by
  have hn' : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn
  apply mul_left_cancel₀ hn'
  rw [mul_inv_cancel_left₀ hn', Finset.mul_sum,
    ← Finset.sum_fiberwise_of_maps_to (g := g) (s := Finset.univ) (t := Finset.univ.image g)
      (fun i hi => Finset.mem_image_of_mem g hi) a]
  refine Finset.sum_congr rfl fun c hc => ?_
  obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hc
  let S := Finset.univ.filter fun j => g j = g i
  have hs : S.Nonempty := ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩
  have hne : (S.card : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Finset.card_pos.mpr hs).ne'
  apply mul_left_cancel₀ hne
  calc
    _ = ∑ _j ∈ S, (n : ℂ) * b (g i) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j hj => ?_
      have h := ha j
      rw [(Finset.mem_filter.mp hj).2, Nat.card_eq_fintype_card, Fintype.card_subtype] at h
      exact h
    _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]

private lemma fix_ne_zero {F : Type} [Field F] {C : Coordinates F} (H : Chambers C)
    (p : Pair C) : Nat.card (H.fix p) ≠ 0 := by
  have : Nonempty (H.fix p) :=
    ⟨⟨1, by simp [Chambers.fix, Chambers.Aligned, Chambers.Carries, Intertwines]⟩⟩
  exact Nat.card_pos.ne'

private lemma cancel_index (m k : ℕ) (hk : k ≠ 0) (x y : ℂ) :
    (m : ℂ)⁻¹ * x * y = (k : ℂ) * (((↑(m * k) : ℂ))⁻¹ * x * y) := by
  have hk' : (k : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hk
  rw [Nat.cast_mul, mul_inv_rev, ← mul_assoc, ← mul_assoc, ← mul_assoc,
    mul_inv_cancel₀ hk', one_mul]

theorem descentFinal : DescentFinalStatement := by
  intro hcomp hfix hconj F _ _ P _ V _ R Y Z A D e f L hrep hlabel hdc hreal
    hlevel hsupp hmatch hi hformula
  have hmem (d : R) := (hlabel d (L.label d)).mpr rfl
  have hl (d : R) := (hreal (L.label d)).mp ⟨d.val, hmem d⟩
  have hsum : D.invariant (parameter Z D e) =
      ∑ C ∈ Finset.univ.image L.label, D.coeff C := by
    apply finsum_mem_eq_sum_of_subset
    · rintro C ⟨hC, hcoeff⟩
      obtain ⟨y, hy⟩ := (hreal C).mpr hC
      have hr := hrep ⟨D.stableClass C, hC⟩
      have hout := (hlevel C y hy).mpr (hsupp C hC hcoeff)
      obtain ⟨z, hz, he⟩ := hr.2.2.2 ⟨y, hout, rfl⟩
      exact Finset.mem_image.mpr ⟨⟨z, hz⟩, Finset.mem_univ _,
        (hlabel _ C).mp (hdc C y z hy he.symm)⟩
    · intro C hC
      obtain ⟨d, _, rfl⟩ := Finset.mem_image.mp hC
      exact hl d
  refine ⟨hsum, ?_, ?_⟩
  · intro hx
    have h : IsEmpty ↥R := ⟨fun d => hx ⟨D.stableClass (L.label d), hl d⟩⟩
    exact ⟨h, by simp [hsum]⟩
  have hn := fix_ne_zero Z.chambers Z.p
  have hcard (d : R) : Nat.card {z // L.label z = L.label d} *
      (L.chart d).C.rationalIndex = Nat.card (Z.chambers.fix Z.p) := by
    have hr := hrep ⟨D.stableClass (L.label d), hl d⟩
    have hm := (hlevel _ _ (hmem d)).mp (hr.1 d.property)
    have hcov (z : P.D.Y) (hz : (L.chart d).Conjugate z) :
        P.D.doubleClass z ∈ P.D.doubleClass '' (↑R : Set P.D.Y) :=
      hr.2.2.2 ⟨z, (hlevel _ _ ((hmatch d z).mpr hz)).mpr hm, rfl⟩
    exact ((hconj hcomp hfix Z.chambers Z.p Z.normalized P.D d.val (L.chart d)).2.2
      R A.GlobalClass L.label (L.label d) hr.2.2.1 hcov
      (fun z => (hlabel z _).symm.trans (hmatch d z.val))).2
  suffices h : ∀ᶠ W in atTop,
      (∀ d, Z.contribution W d = ((L.chart d).C.rationalIndex : ℂ) * D.coeff (L.label d) f) ∧
      (Nat.card (Z.chambers.fix Z.p) : ℂ)⁻¹ * ∑ d, Z.contribution W d =
        D.invariant (parameter Z D e) f by
    refine ⟨h, fun hstart => ?_⟩
    obtain ⟨W, hW, hW'⟩ := (hstart.and h).exists
    exact hW.trans hW'.2
  filter_upwards [eventually_all.mpr hformula] with W hW
  have hw (d : R) : Z.contribution W d =
      ((L.chart d).C.rationalIndex : ℂ) * D.coeff (L.label d) f := by
    have hk : (L.chart d).C.rationalIndex ≠ 0 := by
      intro hk
      exact hn (by rw [← hcard d, hk, mul_zero])
    have hf := hW d
    unfold Rational.Formula at hf
    rw [hf, Subgroup.index_map_of_injective _ (hi d).1, (hi d).2]
    exact cancel_index _ _ hk _ _
  refine ⟨hw, ?_⟩
  rw [hsum, LinearMap.sum_apply]
  apply sum_classes L.label _ hn (fun C => D.coeff C f) (Z.contribution W)
  intro d
  rw [hw, ← mul_assoc, ← Nat.cast_mul, hcard]

end Langlands.Stabilization.Descent
