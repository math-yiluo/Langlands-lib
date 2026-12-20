import Langlands.Endoscopy.CoTempered.AubertOperatorStatement
import Langlands.Representation.Schur.CountableDimensionProof

/-! # Proportionality survives a regular specialization

This file proves `RegularSpecializationStatement`: two regular families of intertwining
maps that are proportional at generic parameters near `0` remain proportional at `0`.
-/

namespace Langlands.Endoscopy.CoTempered
open Filter Topology

universe u v w

section Specialization
variable {H : Type u} [Group H] {X : Type v} [AddCommGroup X] [Module ℂ X]
  {Y : Type w} [AddCommGroup Y] [Module ℂ Y]

/-- Schur's lemma at one parameter: a map intertwining two irreducible representations,
the source of countable dimension, is a multiple of any nonzero intertwining map. -/
theorem exists_eq_smul_of_irreducible (ρ : Representation ℂ H X) (σ : Representation ℂ H Y)
    (hrank : Module.rank ℂ X ≤ Cardinal.aleph0) (hρ : ρ.IsIrreducible) (hσ : σ.IsIrreducible)
    (T U : X →ₗ[ℂ] Y) (hT : ∀ h x, T (ρ h x) = σ h (T x)) (hU : ∀ h x, U (ρ h x) = σ h (U x))
    (hne : U ≠ 0) : ∃ d : ℂ, T = d • U := by
  let Us : ρ.IntertwiningMap σ := ⟨U, fun h => LinearMap.ext fun x => hU h x⟩
  have hbij : Function.Bijective U := by
    rcases Representation.IsIrreducible.bijective_or_eq_zero Us with h | h
    · exact h
    · exfalso
      apply hne
      ext x
      exact congrArg (fun f : ρ.IntertwiningMap σ => f x) h
  let e : X ≃ₗ[ℂ] Y := LinearEquiv.ofBijective U hbij
  have he : ∀ x, e x = U x := fun _ => rfl
  let g : ρ.IntertwiningMap ρ :=
    ⟨e.symm.toLinearMap ∘ₗ T, fun h => LinearMap.ext fun x => by
      apply e.injective
      show e (e.symm (T (ρ h x))) = e (ρ h (e.symm (T x)))
      rw [LinearEquiv.apply_symm_apply, he, hU, ← he, LinearEquiv.apply_symm_apply, hT]⟩
  obtain ⟨d, hd, -⟩ := countableDimensionalSchur ρ hrank hρ g
  refine ⟨d, ?_⟩
  ext x
  have hx := congrArg (fun f : ρ.IntertwiningMap ρ => f x) hd
  change e.symm (T x) = d • x at hx
  have := congrArg e hx
  rw [LinearEquiv.apply_symm_apply, map_smul, he] at this
  simpa using this

end Specialization

theorem regularSpecialization : RegularSpecializationStatement.{u, v, w} := by
  intro H _ X _ _ Y _ _ ρ σ T U hrank hgen hU
  classical
  obtain ⟨x₀, hx₀⟩ : ∃ x₀, U.op 0 x₀ ≠ 0 := by
    by_contra h
    exact hU (LinearMap.ext fun x => not_not.1 fun hx => h ⟨x, hx⟩)
  obtain ⟨φ, hφ⟩ : ∃ φ : Module.Dual ℂ Y, φ (U.op 0 x₀) ≠ 0 := by
    by_contra h
    exact hx₀ ((Module.forall_dual_apply_eq_zero_iff ℂ _).1 fun ψ =>
      not_not.1 fun hψ => h ⟨ψ, hψ⟩)
  let F : Filter ℂ := 𝓝[≠] (0 : ℂ) ⊓ 𝓟 {s | (ρ s).IsIrreducible ∧ (σ s).IsIrreducible}
  have : F.NeBot := frequently_iff_neBot.1 hgen
  have hF : F ≤ 𝓝 0 := inf_le_left.trans nhdsWithin_le_nhds
  have hirr : ∀ᶠ s in F, (ρ s).IsIrreducible ∧ (σ s).IsIrreducible :=
    mem_inf_of_right (mem_principal_self _)
  have hne : ∀ᶠ s in F, φ (U.op s x₀) ≠ 0 :=
    ((U.regular x₀ φ).eventually (eventually_ne_nhds hφ)).filter_mono hF
  have hprop : ∀ᶠ s in F, ∃ d : ℂ, T.op s = d • U.op s := by
    filter_upwards [T.intertwines.filter_mono hF, U.intertwines.filter_mono hF, hirr, hne]
      with s hTs hUs hs hns
    refine exists_eq_smul_of_irreducible (ρ s) (σ s) hrank hs.1 hs.2 (T.op s) (U.op s) hTs hUs ?_
    intro h0
    apply hns
    rw [h0]
    simp
  have hcross : ∀ x (ψ : Module.Dual ℂ Y),
      ψ (T.op 0 x) * φ (U.op 0 x₀) = φ (T.op 0 x₀) * ψ (U.op 0 x) := by
    intro x ψ
    have h1 : Tendsto (fun s => ψ (T.op s x) * φ (U.op s x₀)) F
        (𝓝 (ψ (T.op 0 x) * φ (U.op 0 x₀))) :=
      ((T.regular x ψ).mul (U.regular x₀ φ)).mono_left hF
    have h2 : Tendsto (fun s => φ (T.op s x₀) * ψ (U.op s x)) F
        (𝓝 (φ (T.op 0 x₀) * ψ (U.op 0 x))) :=
      ((T.regular x₀ φ).mul (U.regular x ψ)).mono_left hF
    have heq : (fun s => φ (T.op s x₀) * ψ (U.op s x)) =ᶠ[F]
        (fun s => ψ (T.op s x) * φ (U.op s x₀)) := by
      filter_upwards [hprop] with s ⟨d, hd⟩
      simp only [hd, LinearMap.smul_apply, map_smul, smul_eq_mul]
      ring
    exact tendsto_nhds_unique h1 (h2.congr' heq)
  refine ⟨φ (T.op 0 x₀) / φ (U.op 0 x₀), ?_⟩
  ext x
  rw [LinearMap.smul_apply]
  rw [← sub_eq_zero]
  refine (Module.forall_dual_apply_eq_zero_iff ℂ _).1 fun ψ => ?_
  rw [map_sub, map_smul, smul_eq_mul, sub_eq_zero, div_mul_eq_mul_div, eq_div_iff hφ]
  exact hcross x ψ

end Langlands.Endoscopy.CoTempered
