import Langlands.Endoscopy.Rigid.GerbeStatement
import Langlands.Endoscopy.Rigid.LevelProjSurjectiveProof
import Langlands.Endoscopy.Rigid.LevelTopology

/-! # Changing the section of an extension of `Γ` by `u`

For two continuous sections `s, s₀` of an extension `1 → u → W → Γ → 1`, the `2`-cocycles
`ξ_s` and `ξ_{s₀}` differ by the coboundary of a continuous `1`-cochain `e : Γ → u(K)`; after
an algebraic Galois-equivariant homomorphism `φ : u → A` the cochain `φ ∘ e` is locally constant,
so `φ ∘ ξ_s` and `φ ∘ ξ_{s₀}` differ by a coboundary in the sense of `IsTwoCoboundary`.
-/

noncomputable section

namespace Langlands.Endoscopy.Rigid

universe u

variable {F K : Type u} [Field F] [Field K] [Algebra F K] [IsGalois F K]

/-- An algebraic homomorphism composed with a continuous map to `u(K)` is locally constant. -/
theorem IsAlgebraicHom.isLocallyConstant_comp {A : Type*} [Group A] {φ : U F K →* A}
    (hφ : IsAlgebraicHom φ) {X : Type*} [TopologicalSpace X] {b : X → U F K}
    (hb : Continuous b) : IsLocallyConstant fun x => φ (b x) := by
  obtain ⟨i, ψ, rfl⟩ := hφ
  exact (IsLocallyConstant.of_discrete ψ).comp_continuous ((continuous_levelProj i).comp hb)

section Coboundary

variable {Γ A : Type*} [Group Γ] [TopologicalSpace Γ] [CommGroup A] [MulDistribMulAction Γ A]

/-- The coboundary of a locally constant `1`-cochain is a coboundary. -/
theorem isTwoCoboundary_of_isLocallyConstant {b : Γ → A} (hb : IsLocallyConstant b) :
    IsTwoCoboundary fun σ τ => σ • b τ * (b (σ * τ))⁻¹ * b σ :=
  ⟨b, hb, fun _ _ => rfl⟩

theorem IsTwoCoboundary.congr {c d : Γ → Γ → A} (hc : IsTwoCoboundary c)
    (h : ∀ σ τ, c σ τ = d σ τ) : IsTwoCoboundary d := by
  obtain ⟨b, hb, hbc⟩ := hc
  exact ⟨b, hb, fun σ τ => (h σ τ).symm.trans (hbc σ τ)⟩

/-- The product of two coboundaries is a coboundary. -/
theorem IsTwoCoboundary.mul {c d : Γ → Γ → A} (hc : IsTwoCoboundary c)
    (hd : IsTwoCoboundary d) : IsTwoCoboundary fun σ τ => c σ τ * d σ τ := by
  obtain ⟨b, hb, hbc⟩ := hc
  obtain ⟨b', hb', hbd⟩ := hd
  refine ⟨fun σ => b σ * b' σ, hb.mul hb', fun σ τ => ?_⟩
  beta_reduce
  rw [hbc, hbd, smul_mul']
  simp only [mul_inv]
  ac_rfl

/-- The inverse of a coboundary is a coboundary. -/
theorem IsTwoCoboundary.inv {c : Γ → Γ → A} (hc : IsTwoCoboundary c) :
    IsTwoCoboundary fun σ τ => (c σ τ)⁻¹ := by
  obtain ⟨b, hb, hbc⟩ := hc
  refine ⟨fun σ => (b σ)⁻¹, hb.inv, fun σ τ => ?_⟩
  beta_reduce
  rw [hbc, smul_inv']
  simp only [mul_inv, inv_inv]

/-- Multiplying by the coboundary of a locally constant `1`-cochain does not change whether a
`2`-cochain is a coboundary. -/
theorem isTwoCoboundary_mul_coboundary_iff {c : Γ → Γ → A} {b : Γ → A}
    (hb : IsLocallyConstant b) :
    IsTwoCoboundary (fun σ τ => c σ τ * (σ • b τ * (b (σ * τ))⁻¹ * b σ)) ↔
      IsTwoCoboundary c := by
  refine ⟨fun h => ?_, fun h => h.mul (isTwoCoboundary_of_isLocallyConstant hb)⟩
  have := h.mul (isTwoCoboundary_of_isLocallyConstant hb).inv
  simpa only [mul_inv_cancel_right] using this

end Coboundary

/-- **Change of section.** For continuous sections `s, s₀` of `W → Γ` with cocycles `ξ, ξ₀`,
there is a continuous `e : Γ → u(K)` with `ξ(σ, τ) = e(σ) · σ(e(τ)) · ξ₀(σ, τ) · e(στ)⁻¹`,
namely `incl (e σ) = s σ · s₀(σ)⁻¹`. -/
theorem UExtension.exists_cochain_of_sections (W : UExtension F K)
    {s s₀ : (K ≃ₐ[F] K) → W.carrier} {ξ ξ₀ : (K ≃ₐ[F] K) → (K ≃ₐ[F] K) → U F K}
    (hs : Continuous s) (hs₀ : Continuous s₀) (hps : ∀ σ, W.proj (s σ) = σ)
    (hps₀ : ∀ σ, W.proj (s₀ σ) = σ) (hξ : ∀ σ τ, W.incl (ξ σ τ) = s σ * s τ * (s (σ * τ))⁻¹)
    (hξ₀ : ∀ σ τ, W.incl (ξ₀ σ τ) = s₀ σ * s₀ τ * (s₀ (σ * τ))⁻¹) :
    ∃ e : (K ≃ₐ[F] K) → U F K, Continuous e ∧
      ∀ σ τ, ξ σ τ = e σ * (σ • e τ) * ξ₀ σ τ * (e (σ * τ))⁻¹ := by
  have hm (σ : K ≃ₐ[F] K) : s σ * (s₀ σ)⁻¹ ∈ W.incl.range := by
    rw [W.range_incl, MonoidHom.mem_ker, map_mul, map_inv, hps, hps₀, mul_inv_cancel]
  choose e he using hm
  refine ⟨e, ?_, fun σ τ => W.injective_incl ?_⟩
  · apply (W.continuous_incl.isClosedEmbedding W.injective_incl).isEmbedding.continuous_iff.mpr
    rw [show W.incl ∘ e = fun σ => s σ * (s₀ σ)⁻¹ from funext he]
    exact hs.mul hs₀.inv
  · have hconj : W.incl (σ • e τ) = s₀ σ * W.incl (e τ) * (s₀ σ)⁻¹ := by
      rw [W.conj_incl, hps₀]
    rw [map_mul, map_mul, map_mul, map_inv, hconj, hξ, hξ₀, he, he, he]
    group

/-- After an algebraic Galois-equivariant homomorphism `φ : u → A`, the cocycles of two
continuous sections differ by the coboundary of a locally constant `1`-cochain. -/
theorem UExtension.exists_comp_cochain_of_sections (W : UExtension F K)
    {s s₀ : (K ≃ₐ[F] K) → W.carrier} {ξ ξ₀ : (K ≃ₐ[F] K) → (K ≃ₐ[F] K) → U F K}
    (hs : Continuous s) (hs₀ : Continuous s₀) (hps : ∀ σ, W.proj (s σ) = σ)
    (hps₀ : ∀ σ, W.proj (s₀ σ) = σ) (hξ : ∀ σ τ, W.incl (ξ σ τ) = s σ * s τ * (s (σ * τ))⁻¹)
    (hξ₀ : ∀ σ τ, W.incl (ξ₀ σ τ) = s₀ σ * s₀ τ * (s₀ (σ * τ))⁻¹)
    {A : Type*} [CommGroup A] [MulDistribMulAction (K ≃ₐ[F] K) A] {φ : U F K →* A}
    (hφ : IsAlgebraicHom φ) (heq : ∀ (σ : K ≃ₐ[F] K) (x : U F K), φ (σ • x) = σ • φ x) :
    ∃ b : (K ≃ₐ[F] K) → A, IsLocallyConstant b ∧
      ∀ σ τ, φ (ξ σ τ) = φ (ξ₀ σ τ) * (σ • b τ * (b (σ * τ))⁻¹ * b σ) := by
  obtain ⟨e, he, hξe⟩ := W.exists_cochain_of_sections hs hs₀ hps hps₀ hξ hξ₀
  refine ⟨fun σ => φ (e σ), hφ.isLocallyConstant_comp (X := K ≃ₐ[F] K) he, fun σ τ => ?_⟩
  rw [hξe, map_mul, map_mul, map_mul, map_inv, heq]
  beta_reduce
  ac_rfl

/-- Whether `c · (φ ∘ ξ_s)⁻¹` is a coboundary does not depend on the continuous section `s`. -/
theorem UExtension.isTwoCoboundary_div_comp_iff (W : UExtension F K)
    {s s₀ : (K ≃ₐ[F] K) → W.carrier} {ξ ξ₀ : (K ≃ₐ[F] K) → (K ≃ₐ[F] K) → U F K}
    (hs : Continuous s) (hs₀ : Continuous s₀) (hps : ∀ σ, W.proj (s σ) = σ)
    (hps₀ : ∀ σ, W.proj (s₀ σ) = σ) (hξ : ∀ σ τ, W.incl (ξ σ τ) = s σ * s τ * (s (σ * τ))⁻¹)
    (hξ₀ : ∀ σ τ, W.incl (ξ₀ σ τ) = s₀ σ * s₀ τ * (s₀ (σ * τ))⁻¹)
    {A : Type*} [CommGroup A] [MulDistribMulAction (K ≃ₐ[F] K) A] {φ : U F K →* A}
    (hφ : IsAlgebraicHom φ) (heq : ∀ (σ : K ≃ₐ[F] K) (x : U F K), φ (σ • x) = σ • φ x)
    (c : (K ≃ₐ[F] K) → (K ≃ₐ[F] K) → A) :
    IsTwoCoboundary (fun σ τ => c σ τ * (φ (ξ σ τ))⁻¹) ↔
      IsTwoCoboundary (fun σ τ => c σ τ * (φ (ξ₀ σ τ))⁻¹) := by
  obtain ⟨b, hb, hφb⟩ :=
    W.exists_comp_cochain_of_sections hs₀ hs hps₀ hps hξ₀ hξ hφ heq
  have hδ := isTwoCoboundary_of_isLocallyConstant hb
  have k₁ (x y z : A) : x * y⁻¹ * z⁻¹ = x * (y * z)⁻¹ := by rw [mul_inv, mul_assoc]
  have k₂ (x y z : A) : x * (y * z)⁻¹ * z = x * y⁻¹ := by
    rw [mul_inv, ← mul_assoc, inv_mul_cancel_right]
  constructor
  · refine fun h => (h.mul hδ.inv).congr fun σ τ => ?_
    rw [hφb]
    exact k₁ _ _ _
  · refine fun h => (h.mul hδ).congr fun σ τ => ?_
    rw [hφb]
    exact k₂ _ _ _

end Langlands.Endoscopy.Rigid
