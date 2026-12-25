import Langlands.Endoscopy.Cover.VerticalCharacter
import Langlands.Endoscopy.Cover.AdmissibleCharacterProof

/-! # Triviality and changes of lift in the algebraic quotient -/

open AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Endoscopy.Cover
open CoverDatum

universe u

private theorem normSign_sq {F K : Type u} [Field F] [Field K] [Algebra F K]
    {T : CommGroupScheme (Spec (CommRingCat.of F))} {R : Type*} [Finite R]
    (D : CoverDatum F K T R) (p : D.lifts) : D.orbitProduct D.normSign p ^ 2 = 1 := by
  unfold orbitProduct
  rw [← Finset.prod_pow]
  apply Finset.prod_eq_one
  intro O _
  unfold normSign
  split_ifs <;> simp

theorem verticalCharacter : VerticalCharacterStatement := by
  intro F K _ _ _ T R _ D χ h
  let f : D.SignedLift →* ℂˣ := ((rootsOfUnity 2 ℂ).subtype.comp (MonoidHom.fst _ _)) *
    ((orbitHom h.toIsCharacterFamily).comp (MonoidHom.snd _ _))
  have hk : D.relations ≤ f.ker := by
    apply (Subgroup.closure_le _).mpr
    intro p hp
    change D.TrivialLift p at hp
    change (p.1 : ℂˣ) * D.orbitProduct χ p.2 = 1
    rw [h.vertical hp.1]
    exact hp.2
  let θ := QuotientGroup.lift D.relations f hk
  have hs (e) : θ (D.inl e) = (e : ℂˣ) := by
    change (e : ℂˣ) * orbitHom h.toIsCharacterFamily 1 = (e : ℂˣ)
    rw [map_one, mul_one]
  have hi : Function.Injective D.inl := by
    intro e e' he
    apply Subtype.ext
    rw [← hs, ← hs, he]
  have ht (p : D.SignedLift) : D.toCover p = 1 ↔ D.TrivialLift p := by
    constructor
    · intro hp
      have hp' : D.forgetLift p.2 = 1 := (congrArg D.projection hp).trans (map_one _)
      refine ⟨hp', ?_⟩
      rw [← h.vertical hp']
      exact (congrArg θ hp).trans (map_one _)
    · intro hp
      exact (QuotientGroup.eq_one_iff p).mpr (Subgroup.subset_closure hp)
  refine ⟨⟨θ, ⟨fun _ => rfl, hs⟩, ?_⟩, hi, ht, ?_⟩
  · intro ψ hψ
    apply DFunLike.ext
    intro y
    obtain ⟨p, rfl⟩ := QuotientGroup.mk'_surjective D.relations y
    exact hψ.1 p
  intro x y
  constructor
  · intro hxy
    obtain ⟨p, hp⟩ : ∃ p, D.toCover p = y / x := QuotientGroup.mk'_surjective D.relations _
    have hp' : D.forgetLift p.2 = 1 := by
      change D.projection (D.toCover p) = 1
      rw [hp, map_div]
      exact div_eq_one.mpr hxy
    let e : rootsOfUnity 2 ℂ := ⟨D.orbitProduct D.normSign p.2,
      (mem_rootsOfUnity _ _).mpr (normSign_sq D p.2)⟩
    have he : D.toCover p = D.inl (p.1 * e) := by
      apply div_eq_one.mp
      change D.toCover p / D.toCover (p.1 * e, 1) = 1
      refine (map_div D.toCover p (p.1 * e, 1)).symm.trans ((ht _).mpr ?_)
      change D.forgetLift (p.2 / 1) = 1 ∧
        ((p.1 / (p.1 * e) : rootsOfUnity 2 ℂ) : ℂˣ) * D.orbitProduct D.normSign (p.2 / 1) = 1
      rw [div_one]
      refine ⟨hp', ?_⟩
      change ((p.1 : ℂˣ) / ((p.1 : ℂˣ) * (e : ℂˣ))) * (e : ℂˣ) = 1
      rw [← div_div, div_self', div_mul_cancel]
    have hy := div_eq_iff_eq_mul.mp (hp.symm.trans he)
    exact ⟨_, hy, fun z hz => hi ((div_eq_iff_eq_mul.mpr hz).symm.trans (div_eq_iff_eq_mul.mpr hy))⟩
  · rintro ⟨z, rfl, _⟩
    rw [map_mul, show D.projection (D.inl z) = 1 from map_one D.forgetLift, one_mul]

end Langlands.Endoscopy.Cover
