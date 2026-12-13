import Langlands.Global.SpecialUnitaryResidueProduct

noncomputable section

open Langlands.GroupScheme.HermitianMatrix Langlands.GroupScheme.SU3Root
open Function Module

set_option autoImplicit false

namespace Langlands.Global

universe u
variable (K : Type u) [Field K] [Finite K] {A : Type u} [CommRing A] [Finite A]

/-- The Euler sign of a quadratic residue algebra, with the negative sign
for the field case. -/
def quadraticResidueSign (A : Type*) [CommRing A] : ℝ := by
  classical
  exact if IsField A then -1 else 1

theorem abs_quadraticResidueSign (A : Type*) [CommRing A] : |quadraticResidueSign A| = 1 := by
  classical
  unfold quadraticResidueSign
  split <;> simp

variable [Algebra K A] [Nontrivial A]

private theorem exists_projection_of_not_isField (hcard : Nat.card A = Nat.card K ^ 2)
    (h : ¬ IsField A) : ∃ p : A →+* K, ∀ x : K, p (algebraMap K A x) = x := by
  obtain ⟨I, hI, hmax⟩ := Ring.exists_maximal_of_not_isField h
  let L := A ⧸ I
  let : Field L := Ideal.Quotient.field I
  have hlt : Nat.card L < Nat.card A := by
    have hs : Surjective (Ideal.Quotient.mk I) := Ideal.Quotient.mk_surjective
    apply lt_of_le_of_ne (Nat.card_le_card_of_surjective _ hs)
    intro he
    have hb := (Nat.bijective_iff_surjective_and_card (Ideal.Quotient.mk I)).mpr ⟨hs, he.symm⟩
    exact hI (by rw [← Ideal.mk_ker (I := I), (RingHom.injective_iff_ker_eq_bot _).mp hb.1])
  have hd : finrank K L = 1 := by
    rw [hcard, Module.natCard_eq_pow_finrank (K := K) (V := L)] at hlt
    have hpos := Module.finrank_pos (R := K) (M := L)
    have := (Nat.pow_lt_pow_iff_right (Finite.one_lt_card (α := K))).mp hlt
    omega
  let e := RingEquiv.ofBijective (algebraMap K L)
    (Algebra.finrank_eq_one_iff_bijective_algebraMap.mp hd)
  exact ⟨e.symm.toRingHom.comp (Ideal.Quotient.mk I), fun x => e.symm_apply_apply x⟩

omit [Finite K] [Finite A] [Nontrivial A] in
private theorem split_coordinates_of_unit_difference (c : RingInvolution A)
    (hc : ∀ x : K, c.bar (algebraMap K A x) = algebraMap K A x)
    {τ : A} (hτ : IsUnit (τ - c.bar τ)) (p : A →+* K) (hp : ∀ x, p (algebraMap K A x) = x) :
    Surjective (fun a : A => (p a, p (c.bar a))) := by
  have hne : p τ - p (c.bar τ) ≠ 0 := by
    rw [← map_sub]
    exact (hτ.map p).ne_zero
  rintro ⟨x, y⟩
  let t := (x - y) / (p τ - p (c.bar τ))
  refine ⟨algebraMap K A y + algebraMap K A t * (τ - algebraMap K A (p (c.bar τ))), ?_⟩
  apply Prod.ext
  · change p _ = x
    rw [map_add, map_mul, map_sub, hp, hp, hp]
    unfold t
    rw [div_mul_cancel₀ _ hne]
    ring
  · change p (c.bar _) = y
    rw [map_add, map_mul, map_sub, hc, hc, hc, map_add, map_mul, map_sub, hp, hp, hp,
      sub_self, mul_zero, add_zero]

/-- The unit difference rules out a ramified quadratic algebra and detects
the nontrivial automorphism of a quadratic field. -/
theorem normalizedFiniteGroupOrder_quadraticResidue
    (hcard : Nat.card A = Nat.card K ^ 2) (c : RingInvolution A)
    (hc : ∀ x : K, c.bar (algebraMap K A x) = algebraMap K A x)
    {τ : A} (hτ : IsUnit (τ - c.bar τ)) {n : ℕ} (H : Form c (Fin (n + 1))) :
    normalizedFiniteGroupOrder (specialUnitarySubgroup H) (Nat.card K) ((n + 1) ^ 2 - 1) =
      specialUnitaryEulerVolume (n + 1) (Nat.card K) (quadraticResidueSign A) := by
  classical
  unfold quadraticResidueSign
  by_cases h : IsField A
  · rw [ite_eq_left h]
    let : Field A := h.toField
    have : Algebra.IsQuadraticExtension K A := ⟨by
      apply Nat.pow_right_injective (Finite.one_lt_card (α := K))
      exact (Module.natCard_eq_pow_finrank (K := K) (V := A)).symm.trans hcard⟩
    let e : A ≃ₐ[K] A := { c.bar with commutes' := hc }
    have he : e ≠ 1 := by
      intro he
      have heτ : c.bar τ = τ := congrArg (fun f : A ≃ₐ[K] A => f τ) he
      exact hτ.ne_zero (sub_eq_zero.mpr heτ.symm)
    have hc' : c = fieldInvolution K A := by
      have hb : c.bar = (fieldInvolution K A).bar :=
        congrArg AlgEquiv.toRingEquiv (conjugation_unique K A e he)
      have hinj : Injective (fun f : RingInvolution A => f.bar) := by
        rintro ⟨f, hf⟩ ⟨g, hg⟩ (hfg : f = g)
        cases hfg
        rfl
      exact hinj hb
    subst c
    exact normalizedFiniteGroupOrder_specialUnitary H
  · rw [ite_eq_right h]
    obtain ⟨p, hp⟩ := exists_projection_of_not_isField K hcard h
    have hs := split_coordinates_of_unit_difference K c hc hτ p hp
    have hb := (Nat.bijective_iff_surjective_and_card _).mpr
      ⟨hs, by rw [Nat.card_prod, hcard, sq]⟩
    apply normalizedFiniteGroupOrder_splitHermitian H p (p.comp c.bar.toRingHom) (fun _ => rfl)
    · exact fun _ _ h₁ h₂ => hb.1 (Prod.ext h₁ h₂)
    · intro x y
      obtain ⟨a, ha⟩ := hs (x, y)
      exact ⟨a, congrArg Prod.fst ha, congrArg Prod.snd ha⟩

end Langlands.Global
