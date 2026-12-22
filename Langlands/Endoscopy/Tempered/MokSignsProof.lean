import Langlands.Endoscopy.Tempered.MokSignsStatement

/-! # From multiplicity bits to the quotient by the central sign -/

noncomputable section
open scoped Classical
set_option autoImplicit false
namespace Langlands.Endoscopy.Tempered
open WeakGlobalization MokComponents

universe j x

namespace WeakGlobalization.Signs
variable {ι : Type j} [Fintype ι] {B : Signs ι} {κ : Type} {odd : κ → Bool} {tag : κ → ι}

private lemma bits : ∀ a : Bit, a = 0 ∨ a = 1 := by decide

private def signMap (B : Signs ι) (tag : κ → ι) : B.raw →+ Additive (κ → ℤˣ) where
  toFun a := Additive.ofMul (mokSignsOf tag a)
  map_zero' := by
    apply Additive.toMul.injective
    funext k
    change (if (0 : Bit) = 0 then (1 : ℤˣ) else -1) = 1
    simp
  map_add' a b := by
    apply Additive.toMul.injective
    funext k
    change (if a.val (tag k) + b.val (tag k) = 0 then (1 : ℤˣ) else -1) =
      mokSignsOf tag a k * mokSignsOf tag b k
    rcases bits (a.val (tag k)) with ha | ha <;> rcases bits (b.val (tag k)) with hb | hb <;>
      simp [ha, hb, mokSignsOf, CharTwo.add_self_eq_zero]

private lemma sign_inj (h : B.MokLabels odd tag) : Function.Injective (signMap B tag) := by
  intro a b he
  have hs : mokSignsOf tag a = mokSignsOf tag b := Additive.ofMul.injective he
  apply Subtype.ext
  funext i
  by_cases hi : B.Active i
  · obtain ⟨k, rfl⟩ := (h.2.2.1 i).mp hi
    have hk := congrFun hs k
    rcases bits (a.val (tag k)) with ha | ha <;> rcases bits (b.val (tag k)) with hb | hb <;>
      simp [mokSignsOf, ha, hb] at hk ⊢
  · rw [a.property.1 i hi, b.property.1 i hi]

private lemma sign_surj (h : B.MokLabels odd tag) :
    Function.Surjective (mokSignsOf (B := B) tag) := by
  intro s
  let a : κ → Bit := fun k => if s k = 1 then 0 else 1
  let z : ι → Bit := fun _ => 0
  have raw : Function.extend tag a z ∈ B.raw := by
    refine ⟨fun i hi => ?_, fun he => by simp [h.1] at he⟩
    rw [Function.extend_apply' _ _ _ (mt (h.2.2.1 i).mpr hi)]
  refine ⟨⟨_,raw⟩, ?_⟩
  funext k
  simp only [mokSignsOf, h.2.1.extend_apply]
  rcases Int.units_eq_one_or (s k) with hk | hk <;> simp [a, hk]

private lemma signs_equiv (A : B.Presentation.{j,x}) (h : B.MokLabels odd tag) :
    ∃ α : A.S ≃ Components odd, ReadsMok A odd tag α := by
  let z : B.raw := ⟨B.z, fun i hi => by simp [Signs.z, hi], fun he => by simp [h.1] at he⟩
  have hz : A.project z = 0 := (A.zero z).mpr ⟨1, fun _ => (one_mul _).symm⟩
  have hc : signMap B tag z = Additive.ofMul (centralSign odd) := by
    apply Additive.ofMul.injective.eq_iff.mpr
    funext k
    change (if B.z (tag k) = 0 then (1 : ℤˣ) else -1) = centralSign odd k
    rw [h.2.2.2 k]
    cases he : odd k <;> simp [centralSign, he]
  let H := Subgroup.zpowers (centralSign odd)
  let m := (QuotientGroup.mk' H).toAdditive.comp (signMap B tag)
  have hk (a : B.raw) : m a = 0 ↔ A.project a = 0 := by
    change (QuotientGroup.mk' H) (mokSignsOf tag a) = 1 ↔ _
    rw [QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff]
    constructor
    · intro ha
      obtain ⟨n, hn⟩ := Subgroup.mem_zpowers_iff.mp ha
      have he : n • z = a := by
        apply sign_inj h
        rw [map_zsmul, hc]
        exact congrArg Additive.ofMul hn
      rw [← he, map_zsmul, hz, smul_zero]
    · intro ha
      obtain ⟨b, hb⟩ := (A.zero a).mp ha
      rcases bits b with rfl | rfl
      · have he : a = 0 := Subtype.ext (funext fun i => (hb i).trans (zero_mul _))
        have hs : mokSignsOf tag a = 1 := Additive.ofMul.injective (by
          change signMap B tag a = 0
          rw [he, map_zero])
        rw [hs]
        exact H.one_mem
      · have he : a = z := Subtype.ext (funext fun i => (hb i).trans (one_mul _))
        rw [he, show mokSignsOf tag z = centralSign odd from Additive.ofMul.injective hc]
        exact Subgroup.mem_zpowers _
  have eq (a b : B.raw) : m a = m b ↔ A.project a = A.project b := by
    rw [← sub_eq_zero, ← map_sub, hk, map_sub, sub_eq_zero]
  obtain ⟨σ, hσ⟩ := A.onto.hasRightInverse
  let f : A.S → Components odd := fun p => (m (σ p)).toMul
  have hf (a : B.raw) : f (A.project a) = (m a).toMul := by
    exact congrArg Additive.toMul ((eq _ _).mpr (hσ _))
  have bij : Function.Bijective f := by
    constructor
    · intro p q hpq
      have he := (eq (σ p) (σ q)).mp (Additive.toMul.injective hpq)
      rwa [hσ p, hσ q] at he
    · intro y
      obtain ⟨s, rfl⟩ := QuotientGroup.mk'_surjective H y
      obtain ⟨a, rfl⟩ := sign_surj h s
      exact ⟨A.project a, hf a⟩
  refine ⟨Equiv.ofBijective f bij, ?_, hf⟩
  intro p q
  obtain ⟨a, rfl⟩ := A.onto p
  obtain ⟨b, rfl⟩ := A.onto q
  change f _ = f _ * f _
  rw [← map_add, hf, hf, hf, map_add]
  rfl

end WeakGlobalization.Signs

open WeakGlobalization.Signs in
theorem mokSigns : MokSignsStatement.{j,x} := by
  intro ι _ B A
  refine ⟨fun {_} _ _ h => signs_equiv A h, ?_⟩
  intro q r tag h hd
  obtain ⟨α, hα⟩ := signs_equiv A h
  refine ⟨α, hα, fun p => ?_⟩
  rw [ell1, Finset.mem_image]
  constructor
  · rintro ⟨a, rfl, ha⟩
    refine ⟨mokSignsOf tag a, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, (hα.2 a).symm⟩
    intro k hk
    simp [mokSignsOf, ha _ ((hd _).mpr ⟨k,rfl,hk⟩)]
  · rintro ⟨s, hs, he⟩
    obtain ⟨a, rfl⟩ := sign_surj h s
    refine ⟨a, α.injective ((hα.2 a).trans he), ?_⟩
    intro i hi
    obtain ⟨k, rfl, hk⟩ := (hd i).mp hi
    have hneg := (Finset.mem_filter.mp hs).2 k hk
    rcases bits (a.val (tag k)) with h0 | h1
    · simp [mokSignsOf, h0] at hneg
    · exact h1

end Langlands.Endoscopy.Tempered
