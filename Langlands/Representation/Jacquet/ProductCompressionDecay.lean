import Langlands.Representation.Jacquet.ProductFactorCompression
import Langlands.HarmonicAnalysis.HarishChandraSchwartz.SpectralRecurrenceDecay

/-! # Decay of coefficients under compression on a tensor-product representation -/

noncomputable section

namespace Langlands.Jacquet

universe uG uV uW uX

variable {G : Type uG} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

/-- Uniform decay of the coefficients `c (C^n F) (b^n)⁻¹`, where `C` is
first-factor compression by an Iwahori contraction `b`, on a representation of
`G × G` isomorphic to an external tensor product. The constant `Q` depends only
on the dimension bound `D` and on `θ`. The eigenvalues of compression by `b` on
both tensor factors are at most `c₀ * θ`, and the coefficients are bounded by
`M' * c₀ ^ (j + k)` on the finite window `j, k < Q * (D + 1)`. -/
theorem exists_coefficient_inl_pow_decay (D : ℕ) {θ : ℝ} (hθ0 : 0 ≤ θ) (hθ : θ < 1) :
    ∃ Q : ℕ, 1 ≤ Q ∧
    ∀ {V : Type uV} [AddCommGroup V] [Module ℂ V]
      {V₁ : Type uW} [AddCommGroup V₁] [Module ℂ V₁]
      {V₂ : Type uX} [AddCommGroup V₂] [Module ℂ V₂]
      (ρ : Representation ℂ (G × G) V) (hρ : IsSmooth ρ)
      (σ : Representation ℂ G V₁) (τ : Representation ℂ G V₂)
      (hσ : IsSmooth σ) (hτ : IsSmooth τ)
      (_e : Representation.Equiv (Induction.BinaryTensor.external σ τ) ρ)
      (H : OpenSubgroup G) (hH : IsCompact (H : Set G))
      [Module.Finite ℂ (fixedVectors σ H.toSubgroup)]
      [Module.Finite ℂ (fixedVectors τ H.toSubgroup)]
      {N M Nbar : Subgroup G} {b : G} (_hb : IsIwahoriContraction H N M Nbar b)
      (c₀ : ℝ) (_hc₀ : 0 < c₀)
      (_hσb : ∀ μ, (compressedAction σ hσ H hH b).HasEigenvalue μ → ‖μ‖ ≤ c₀ * θ)
      (_hτb : ∀ μ, (compressedAction τ hτ H hH b).HasEigenvalue μ → ‖μ‖ ≤ c₀ * θ),
      Module.finrank ℂ (fixedVectors ρ (H.prod H).toSubgroup) ≤ D →
      ∀ (c : V →ₗ[ℂ] G → ℂ), (∀ (x : G × G) (v : V) (g : G), c (ρ x v) g = c v (x.2⁻¹ * g * x.1)) →
      ∀ (F : fixedVectors ρ (H.prod H).toSubgroup) (M' : ℝ),
      (∀ j < Q * (D + 1), ∀ k < Q * (D + 1),
        ‖c ((compressedAction (ρ.comp (MonoidHom.inl G G)) (isSmooth_comp_inl ρ hρ) H hH b ^ j)
            ⟨F, mem_fixedVectors_inl_of_mem_prod F.property⟩ : V) (b ^ k)⁻¹‖ ≤
          M' * c₀ ^ (j + k)) →
      ∀ n : ℕ,
        ‖c ((compressedAction (ρ.comp (MonoidHom.inl G G)) (isSmooth_comp_inl ρ hρ) H hH b ^ n)
            ⟨F, mem_fixedVectors_inl_of_mem_prod F.property⟩ : V) (b ^ n)⁻¹‖ ≤
          c₀ ^ (n + n) * (4 ^ D * M' * (1 / 2) ^ (n / Q) * (1 / 2) ^ (n / Q)) := by
  obtain ⟨Q, hQ1, hQ⟩ :=
    HarishChandraSchwartz.exists_pow_decay_two_of_eigenvalue_le_mul.{uV} D hθ0 hθ
  refine ⟨Q, hQ1, ?_⟩
  intro V _ _ V₁ _ _ V₂ _ _ ρ hρ σ τ hσ hτ e H hH _ _ N M Nbar b hb c₀ hc₀ hσb hτb hD c hc
    F M' hwin n
  have := (finiteDimensional_fixedVectors_of_tensorEquiv σ τ hσ hτ ρ hρ e H hH).1
  let W := fixedVectors ρ (H.prod H).toSubgroup
  let T₁ : Module.End ℂ W := compressedAction ρ hρ (H.prod H) (isCompact_prod_self H hH) (b, 1)
  let T₂ : Module.End ℂ W := compressedAction ρ hρ (H.prod H) (isCompact_prod_self H hH) (1, b)
  let ℓ : W →ₗ[ℂ] ℂ := ((LinearMap.proj (R := ℂ) (φ := fun _ : G => ℂ) 1) ∘ₗ c) ∘ₗ W.subtype
  have hkey : ∀ j k : ℕ, ℓ ((T₂ ^ k) ((T₁ ^ j) F)) =
      c ((compressedAction (ρ.comp (MonoidHom.inl G G)) (isSmooth_comp_inl ρ hρ) H hH b ^ j)
        ⟨F, mem_fixedVectors_inl_of_mem_prod F.property⟩ : V) (b ^ k)⁻¹ := by
    intro j k
    change c ((T₂ ^ k) ((T₁ ^ j) F) : V) 1 = _
    rw [coefficient_compressedAction_inr_pow ρ hρ H hH hb c hc k ((T₁ ^ j) F),
      compressedAction_prod_inl_pow_coe ρ hρ H hH b j F]
  have hT₁ : ∀ μ, T₁.HasEigenvalue μ → ‖μ‖ ≤ c₀ * θ := by
    intro μ hμ
    obtain ⟨Z, hZ⟩ := hμ.exists_hasEigenvector
    rw [Module.End.hasEigenvector_iff, Module.End.mem_eigenspace_iff] at hZ
    apply hσb
    refine hasEigenvalue_of_tensorEquiv_inl σ τ ρ hρ e hσ H hH b
      ⟨Z, mem_fixedVectors_inl_of_mem_prod Z.property⟩ ?_ ?_
    · intro h0
      apply hZ.2
      have h1 : (Z : V) = 0 := congrArg Subtype.val h0
      exact Subtype.ext h1
    · apply Subtype.ext
      rw [← compressedAction_prod_inl_coe ρ hρ H hH b Z]
      exact congrArg Subtype.val hZ.1
  have hT₂ : ∀ μ, T₂.HasEigenvalue μ → ‖μ‖ ≤ c₀ * θ := by
    intro μ hμ
    obtain ⟨Z, hZ⟩ := hμ.exists_hasEigenvector
    rw [Module.End.hasEigenvector_iff, Module.End.mem_eigenspace_iff] at hZ
    apply hτb
    refine hasEigenvalue_of_tensorEquiv_inr σ τ ρ hρ e hτ H hH b
      ⟨Z, mem_fixedVectors_inr_of_mem_prod Z.property⟩ ?_ ?_
    · intro h0
      apply hZ.2
      have h1 : (Z : V) = 0 := congrArg Subtype.val h0
      exact Subtype.ext h1
    · apply Subtype.ext
      rw [← compressedAction_prod_inr_coe ρ hρ H hH b Z]
      exact congrArg Subtype.val hZ.1
  have hmain := hQ T₁ T₂ hD c₀ hc₀ hT₁ hT₂ ℓ F M'
    (fun j hj k hk => by rw [hkey]; exact hwin j hj k hk) n
  rwa [hkey] at hmain

end Langlands.Jacquet
