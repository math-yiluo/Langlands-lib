import Langlands.Stabilization.Ordinary.Local.ApproximationQuotient
import Langlands.HarmonicAnalysis.CharacterSeparation
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Algebra.BigOperators.GroupWithZero.Action
import Mathlib.RingTheory.RootsOfUnity.Basic
import Mathlib.Tactic.Choose
import Mathlib.Tactic.Group

/-! # The finite quotient and its local generators -/

open Langlands.Endoscopy.TwistedConjugacy

namespace Langlands.Stabilization.Ordinary.Local

universe u v w x y

section Relative

variable {Γ I A : Type*} [Group Γ] [CommGroup A] [MulDistribMulAction Γ A]

private theorem torusRoot (e : A ≃* (I → ℂˣ)) (a : A) {n : ℕ} (hn : 0 < n) :
    ∃ b : A, b ^ n = a := by
  have root (u : ℂˣ) : ∃ v : ℂˣ, v ^ n = u := by
    obtain ⟨v, hv⟩ := IsAlgClosed.exists_pow_nat_eq (u : ℂ) hn
    have h : v ≠ 0 := by
      rintro rfl
      rw [zero_pow hn.ne'] at hv
      exact u.ne_zero hv.symm
    exact ⟨Units.mk0 v h, Units.ext (by rw [Units.val_pow_eq_pow_val]; exact hv)⟩
  choose b hb using fun i => root (e a i)
  refine ⟨e.symm b, e.injective ?_⟩
  rw [map_pow, e.apply_symm_apply]
  exact funext hb

private theorem torsionRepresentative [Fintype Γ] (e : A ≃* (I → ℂˣ)) (z : Cocycle Γ A) :
    ∃ d : Cocycle Γ A, (∀ g, d.val g ^ Fintype.card Γ = 1) ∧
      Quotient.mk (cohomologySetoid Γ A) z = Quotient.mk _ d := by
  let a := ∏ h, z.val h
  have hprod (g : Γ) : z.val g ^ Fintype.card Γ * (g • a) = a := by
    unfold a
    rw [Finset.smul_prod', ← Finset.card_univ, ← Finset.prod_const,
      ← Finset.prod_mul_distrib]
    simp_rw [← z.property]
    exact Equiv.prod_comp (Equiv.mulLeft g) z.val
  obtain ⟨b, hb⟩ := torusRoot e a (Fintype.card_pos (α := Γ))
  let d : Cocycle Γ A := ⟨fun g => b⁻¹ * z.val g * (g • b), by
    intro g h
    dsimp only
    rw [z.property, mul_smul, smul_mul', smul_mul', smul_inv']
    group⟩
  refine ⟨d, fun g => ?_, Quotient.sound ⟨b, fun _ => rfl⟩⟩
  change (b⁻¹ * z.val g * (g • b)) ^ Fintype.card Γ = 1
  rw [mul_pow, mul_pow, inv_pow, ← smul_pow', hb, mul_assoc, hprod, inv_mul_cancel]

private theorem finiteRelative [Finite Γ] [Finite I] (e : A ≃* (I → ℂˣ)) :
    Finite (H1 Γ A) := by
  let := Fintype.ofFinite Γ
  let n := Fintype.card Γ
  have : NeZero n := ⟨Fintype.card_pos.ne'⟩
  let D := {d : Cocycle Γ A // ∀ g, d.val g ^ n = 1}
  let f : D → Γ → I → rootsOfUnity n ℂ := fun d g i =>
    ⟨e (d.val.val g) i, (mem_rootsOfUnity _ _).mpr (by
      rw [← Pi.pow_apply, ← map_pow, d.property, map_one, Pi.one_apply])⟩
  have : Finite D := Finite.of_injective f (by
    intro d d' h
    refine Subtype.ext (Subtype.ext (funext fun g => e.injective (funext fun i => ?_)))
    exact congrArg Subtype.val (congrFun (congrFun h g) i))
  refine Finite.of_surjective (fun d : D => Quotient.mk (cohomologySetoid Γ A) d.val) ?_
  intro c
  obtain ⟨z, rfl⟩ := Quotient.exists_rep c
  obtain ⟨d, hd, hz⟩ := torsionRepresentative e z
  exact ⟨⟨d, hd⟩, hz.symm⟩

end Relative

section Characters

variable {Q : Type*} [CommGroup Q] [TopologicalSpace Q]

private theorem separatedEq (hs : ∀ a : Q, (∀ χ : Q →ₜ* ℂˣ, χ a = 1) → a = 1)
    (a b : Q) (h : ∀ χ : Q →ₜ* ℂˣ, χ a = χ b) : a = b := by
  apply div_eq_one.mp
  exact hs _ fun χ => by rw [map_div, h, div_self']

private theorem finiteByCharacters [Finite (Q →ₜ* ℂˣ)]
    (hs : ∀ a : Q, (∀ χ : Q →ₜ* ℂˣ, χ a = 1) → a = 1) : Finite Q := by
  let n := Nat.card (Q →ₜ* ℂˣ)
  have : NeZero n := ⟨Nat.card_pos.ne'⟩
  let f : Q → (Q →ₜ* ℂˣ) → rootsOfUnity n ℂ := fun a χ =>
    ⟨χ a, (mem_rootsOfUnity _ _).mpr (by
      rw [← ContinuousMonoidHom.pow_apply, show χ ^ n = 1 from pow_card_eq_one']
      rfl)⟩
  exact Finite.of_injective f fun a b h =>
    separatedEq hs a b fun χ => congrArg Subtype.val (congrFun h χ)

private theorem ontoByRestriction [IsTopologicalGroup Q] [DiscreteTopology Q] [Finite Q]
    {T : Type*} [CommGroup T] (π : T →* Q)
    (h : ∀ χ : Q →ₜ* ℂˣ, (∀ t, χ (π t) = 1) → χ = 1) : Function.Surjective π := by
  intro a
  change a ∈ π.range
  by_contra ha
  let q := QuotientGroup.mk' π.range
  have : IsClosed (π.range : Set Q) := isClosed_discrete _
  have hn : q a ≠ 1 := fun e => ha (QuotientGroup.eq_one_iff _ |>.mp e)
  obtain ⟨ψ, hψ⟩ :=
    Langlands.HarmonicAnalysis.CharacterSeparation.exists_discrete_character _ hn
  let χ : Q →ₜ* ℂˣ :=
    { ψ.toMonoidHom.comp q with continuous_toFun := continuous_of_discreteTopology }
  have e : χ = 1 := by
    apply h
    intro t
    change ψ (q (π t)) = 1
    rw [show q (π t) = 1 from (QuotientGroup.eq_one_iff _).mpr ⟨t, rfl⟩, map_one]
  exact hψ (DFunLike.congr_fun e a)

end Characters

theorem approximationQuotient : ApproximationQuotientStatement.{u,v,w,x,y} := by
  intro Γ _ _ I _ A _ _ e
  have hf : Finite (H1 Γ A) := finiteRelative e
  refine ⟨hf, ?_⟩
  intro T R _ _ _ _ _ _ S Q q P hP hN hs hlocal heq
  have : Finite (Q →ₜ* ℂˣ) := Finite.of_surjective P hP
  have hQ : Finite Q := finiteByCharacters hs
  have : IsClosed (S.topologicalClosure : Set (T × T × T × R)) :=
    S.isClosed_topologicalClosure
  have hD : DiscreteTopology Q := inferInstance
  let π : T →* Q := q.comp (MonoidHom.mk' (fun t : T => (t, 1, 1, 1)) (by
    intro a b
    simp))
  let ρ : R →* Q := q.comp (MonoidHom.mk' (fun r : R => (1, 1, 1, r)) (by
    intro a b
    simp))
  have hq : Continuous q := QuotientGroup.continuous_mk
  refine ⟨hQ, hD, π, ρ, hq.comp (show Continuous (fun t : T => (t, (1 : T), (1 : T), (1 : R)))
    from by fun_prop), ?_, hq.comp (show Continuous (fun r : R => ((1 : T), (1 : T), (1 : T), r))
    from by fun_prop), ?_⟩
  · apply ontoByRestriction
    intro χ h
    obtain ⟨c, rfl⟩ := hP χ
    rw [hlocal c h, hN]
  · intro a b c r
    have h₂ : π b = q (1, b, 1, 1) := by
      apply separatedEq hs
      intro χ
      obtain ⟨d, rfl⟩ := hP χ
      exact (heq d b).1
    have h₃ : π c = q (1, 1, c, 1) := by
      apply separatedEq hs
      intro χ
      obtain ⟨d, rfl⟩ := hP χ
      exact (heq d c).2
    rw [h₂, h₃]
    change q (a, 1, 1, 1) * _ * _ * q (1, 1, 1, r) = _
    rw [← map_mul, ← map_mul, ← map_mul]
    simp

end Langlands.Stabilization.Ordinary.Local
