import Mathlib.RingTheory.Invariant.Basic
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.GroupTheory.Perm.Cycle.Type
import Mathlib.LinearAlgebra.LinearIndependent.Basic

/-! # Trace one under an invertible exponent hypothesis on geometric inertia -/

namespace Langlands.Ngo.Hitchin.TameInertia

open Finset

universe u v

variable {B : Type u} [CommRing B] {G : Type v} [Group G] [Fintype G]
  [MulSemiringAction G B]

private theorem card_ne_zero {Ω : Type*} [Field Ω] {n : ℕ}
    (hn : (n : Ω) ≠ 0) (h : ∀ g : G, g ^ n = 1) : (Fintype.card G : Ω) ≠ 0 := by
  intro h0
  have hd := (CharP.cast_eq_zero_iff Ω (ringChar Ω) _).mp h0
  have hp : Fact (ringChar Ω).Prime :=
    ⟨(CharP.char_is_prime_or_zero Ω _).resolve_right fun he ↦ by
      rw [he, zero_dvd_iff] at hd
      exact Fintype.card_ne_zero hd⟩
  obtain ⟨g, hg⟩ := exists_prime_orderOf_dvd_card (ringChar Ω) hd
  apply hn
  apply (CharP.cast_eq_zero_iff Ω (ringChar Ω) _).mpr
  rw [← hg]
  exact orderOf_dvd_of_pow_eq_one (h g)

private theorem trace_nonzero {Ω : Type*} [Field Ω] (x : B →+* Ω) {n : ℕ}
    (hn : (n : Ω) ≠ 0)
    (h : ∀ g : G, (∀ b, x (g • b) = x b) → g ^ n = 1)
    (hz : ∀ b : B, ∑ g : G, x (g • b) = 0) : False := by
  classical
  let f : G → (B →* Ω) := fun g ↦ (x.comp (MulSemiringAction.toRingHom G B g)).toMonoidHom
  let H : Subgroup G :=
    { carrier := {g | ∀ b, x (g • b) = x b}
      one_mem' := fun b ↦ by simp
      mul_mem' := fun {g j} hg hj b ↦ by rw [mul_smul, hg, hj]
      inv_mem' := fun {g} hg b ↦ by simpa using (hg (g⁻¹ • b)).symm }
  have hc : (Fintype.card H : Ω) ≠ 0 := by
    apply card_ne_zero hn
    intro g
    exact Subtype.ext (h g g.property)
  let c : (B →* Ω) → Ω := fun y ↦ (univ.filter fun g ↦ f g = y).card
  have hsum : ∑ y ∈ univ.image f, c y • (y : B → Ω) = 0 := by
    funext b
    rw [Finset.sum_apply, Pi.zero_apply]
    have he := Finset.sum_comp (s := univ) (fun y : B →* Ω ↦ y b) f
    simpa [c, nsmul_eq_mul] using he.symm.trans (hz b)
  have he : f 1 = x.toMonoidHom := by ext b; change x ((1 : G) • b) = x b; simp
  have hz' := linearIndependent_iff'.mp (linearIndependent_monoidHom B Ω)
    _ c hsum x.toMonoidHom (mem_image.mpr ⟨1, mem_univ _, he⟩)
  have hcard : Fintype.card H = (univ.filter fun g ↦ f g = x.toMonoidHom).card := by
    refine Fintype.card_of_subtype _ ?_
    intro g
    rw [mem_filter, and_iff_right (mem_univ _)]
    exact ⟨fun he b ↦ DFunLike.congr_fun he b, fun hg ↦ MonoidHom.ext hg⟩
  exact hc (by rw [hcard]; exact hz')

private theorem sum_fixed (b : B) (g : G) :
    g • (∑ j : G, j • b) = ∑ j : G, j • b := by
  simp_rw [smul_sum, ← mul_smul]
  exact Equiv.sum_comp (Equiv.mulLeft g) fun j ↦ j • b

/-- A tame action admits a trace-one element even when the total group order
vanishes in some residue fields. -/
theorem trace_one (n : ℕ) (hn : IsUnit (n : B))
    (h : ∀ (g : G) (Ω : Type u) [Field Ω] [IsAlgClosed Ω] (x : B →+* Ω),
      (∀ b, x (g • b) = x b) → g ^ n = 1) :
    ∃ w : B, ∑ g : G, g • w = 1 := by
  classical
  let A := FixedPoints.subalgebra ℤ B G
  let T : Ideal A :=
    { carrier := {z | ∃ b : B, ∑ g : G, g • b = z.val}
      zero_mem' := ⟨0, by simp⟩
      add_mem' := by
        rintro z y ⟨b, hb⟩ ⟨c, hc⟩
        exact ⟨b + c, by simp only [smul_add, sum_add_distrib, hb, hc]; rfl⟩
      smul_mem' := by
        rintro z y ⟨b, hb⟩
        refine ⟨z.val * b, ?_⟩
        have he : ∀ g : G, g • z.val = z.val := z.property
        simp only [smul_mul', he, ← mul_sum, hb]
        rfl }
  suffices (1 : A) ∈ T from this
  by_contra h1
  obtain ⟨P, hP, hTP⟩ := T.exists_le_maximal (fun e ↦ h1 (by rw [e]; exact Submodule.mem_top))
  have hi : Algebra.IsIntegral A B := Algebra.IsInvariant.isIntegral A B G
  obtain ⟨Q, hQ, hQP⟩ := Ideal.exists_ideal_over_maximal_of_isIntegral (S := B) P
    (by
      intro a ha
      have ha0 : a = 0 := Subtype.ext ha
      rw [ha0]
      exact P.zero_mem)
  let _ := Ideal.Quotient.field Q
  let Ω := AlgebraicClosure (B ⧸ Q)
  let x : B →+* Ω := (algebraMap (B ⧸ Q) Ω).comp (Ideal.Quotient.mk Q)
  have hn' : (n : Ω) ≠ 0 := by simpa using (hn.map x).ne_zero
  apply trace_nonzero x hn' (fun g ↦ h g Ω x)
  intro b
  let z : A := ⟨∑ g : G, g • b, sum_fixed b⟩
  have hz : z ∈ P := hTP (show z ∈ T from ⟨b, rfl⟩)
  rw [← hQP] at hz
  have hmem : ∑ g : G, g • b ∈ Q := hz
  rw [← map_sum]
  exact (congrArg (algebraMap (B ⧸ Q) Ω) (Ideal.Quotient.eq_zero_iff_mem.mpr hmem)).trans
    (map_zero _)

end Langlands.Ngo.Hitchin.TameInertia
