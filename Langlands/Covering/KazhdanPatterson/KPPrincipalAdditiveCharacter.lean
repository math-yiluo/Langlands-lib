import Langlands.Covering.KazhdanPatterson.KPPrincipalWhittakerBound

/-! # Primitive characters on a principal congruence layer -/

noncomputable section

namespace Langlands.KazhdanPatterson

open PrincipalLayer Matrix

/-- A field character with conductor the embedded ring induces primitive characters
on its principal quotients, with explicit evaluation on congruence matrices. -/
def KPPrincipalAdditiveCharacterStatement : Prop :=
  ∀ (O F : Type) [CommRing O] [IsDomain O] [Field F] (ι : O →+* F),
    Function.Injective ι → ∀ (Φ : AddChar F ℂˣ), (∀ a, Φ (ι a) = 1) →
    (∀ y : F, (∀ a, Φ (y * ι a) = 1) → ∃ b, ι b = y) →
    ∀ (t : O) (ht : t ≠ 0), ∃ ψ : AddChar (O ⧸ ideal t) ℂˣ, ψ.IsPrimitive ∧
      (∀ a, ψ (reduction t a) = Φ (ι a / ι t)) ∧
      ∀ (r : ℕ) (x : level r t), whittaker r ht ψ x =
        Φ (∑ i : Fin r, ι (x.val.val i.castSucc i.succ) / ι t ^ 2)

theorem kpPrincipalAdditiveCharacter : KPPrincipalAdditiveCharacterStatement := by
  intro O F _ _ _ ι hi Φ hΦ hc t ht
  have ht' : ι t ≠ 0 := (map_ne_zero_iff ι hi).mpr ht
  let f : O ⧸ ideal t → ℂˣ := fun z => Φ (ι (Quotient.out z) / ι t)
  have hf (a : O) : f (reduction t a) = Φ (ι a / ι t) := by
    have he := Ideal.Quotient.eq.mp (Ideal.Quotient.mk_out (reduction t a))
    obtain ⟨b,hb⟩ := Ideal.mem_span_singleton.mp he
    dsimp only [f]
    rw [sub_eq_iff_eq_add.mp hb, map_add, map_mul, add_div, mul_div_cancel_left₀ _ ht',
      AddChar.map_add_eq_mul, hΦ, one_mul]
  let ψ : AddChar (O ⧸ ideal t) ℂˣ := {
    toFun := f
    map_zero_eq_one' := by simpa using hf 0
    map_add_eq_mul' := by
      intro x y
      obtain ⟨a,rfl⟩ := Ideal.Quotient.mk_surjective x
      obtain ⟨b,rfl⟩ := Ideal.Quotient.mk_surjective y
      change f (reduction t a + reduction t b) = _
      rw [← map_add, hf, hf, hf, map_add, add_div, AddChar.map_add_eq_mul] }
  have hψ (a : O) : ψ (reduction t a) = Φ (ι a / ι t) := hf a
  refine ⟨ψ, ?_, hψ, ?_⟩
  · intro x hx he
    obtain ⟨a,rfl⟩ := Ideal.Quotient.mk_surjective x
    apply hx
    obtain ⟨b,hb⟩ := hc (ι a / ι t) (fun d => by
      have h := DFunLike.congr_fun he (reduction t d)
      change ψ (reduction t a * reduction t d) = 1 at h
      rw [← map_mul, hψ, map_mul, ← div_mul_eq_mul_div] at h
      exact h)
    apply Ideal.Quotient.eq_zero_iff_mem.mpr
    apply Ideal.mem_span_singleton.mpr
    refine ⟨b, hi ?_⟩
    rw [map_mul, hb, mul_div_cancel₀ _ ht']
  · intro r x
    obtain ⟨X,hX⟩ := mem_level.mp x.property
    change ψ (trace _) = _
    rw [symbol_eq ht x X hX, trace_shift]
    change ψ (∑ i : Fin r, reduction t (X i.castSucc i.succ)) = _
    rw [← map_sum, hψ, map_sum, Finset.sum_div]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [hX, Matrix.add_apply, Matrix.one_apply,
      (show i.castSucc ≠ i.succ from Fin.castSucc_lt_succ.ne), ↓reduceIte,
      zero_add, Matrix.smul_apply, smul_eq_mul, map_mul]
    field_simp

end Langlands.KazhdanPatterson
