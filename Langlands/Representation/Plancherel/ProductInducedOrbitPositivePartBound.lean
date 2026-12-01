import Langlands.Representation.Plancherel.ProductInducedOrbitCompressionBound
import Langlands.HarmonicAnalysis.HarishChandraSchwartz.SpectralPositivePartDecay

/-! # Uniform decay of the positive part of compressed orbit coefficients

Let `b` be an Iwahori contraction of a compact open subgroup `H`, and let `c₀ > 0`. Suppose
that at every point of a unitary orbit the compression eigenvalues of `b` on the normalized
induction `I(A)` have modulus at most `c₀`, and that those on `I(A^∨)` have modulus at most
`c₀`, and at most `c₀ r₀` when they have modulus `< c₀`, for a fixed `r₀ < 1`. This module
proves that a translation-finite function on `ℤ` that equals
`k ↦ c₀⁻ᵏ E(Cⁿ q)_ω(b⁻ᵏ)` on a right half-line has positive part at `n` at most `B c₀ⁿ rⁿ`,
with `B` and `r < 1` uniform over the orbit (`exists_unitaryOrbitCoefficient_positivePart_bound`).
Here `C` is the compression by `b` on the `H`-fixed orbit sections of the first factor.

The module also records the predicate form of the bound of compression eigenvalues by central
exponents of the normalized Jacquet module (`normalized_compression_eigenvalue_pred`).
-/

noncomputable section

set_option maxHeartbeats 800000
set_option maxRecDepth 4096

open CategoryTheory MeasureTheory
open scoped NNReal TensorProduct

namespace Langlands.Jacquet

universe uG uV uW uX

section Predicate

/-- **Compression eigenvalues and central exponents.** If every central exponent `χ` of the
normalized Jacquet module of `A` along `N` satisfies a predicate `P` at the central contracting
point `z`, and `P 0` holds, then `P(δ_N(z)^{-1/2} μ)` holds for every eigenvalue `μ` of the
compression by `z` on the `K`-fixed vectors of `A`. -/
theorem normalized_compression_eigenvalue_pred
    {Γ : Type uG} [Group Γ] [TopologicalSpace Γ] [LocallyCompactSpace Γ]
    [NonarchimedeanGroup Γ] (N M Nbar : Subgroup Γ)
    (hN : IsClosed (N : Set Γ)) (hMN : M ≤ Subgroup.normalizer N)
    (hbasis : HasIwahoriContractionBasis N M Nbar)
    (A : SmoothRep.{0, uG, uV} ℂ Γ) (hA : A.IsAdmissible)
    (K : OpenSubgroup Γ) (hK : IsCompact (K : Set Γ))
    (z : Subgroup.center M)
    (h : IsIwahoriContraction K N M Nbar ((z : M) : Γ))
    (P : ℂ → Prop) (hP0 : P 0)
    (hbound : ∀ χ : Subgroup.center M →* ℂˣ,
      IsCentralExponent
        ((Aubert.General.normalizedJacquetFunctor N M hN hMN).obj A).representation χ →
      P (χ z : ℂ))
    {μ : ℂ} (hμ : (compressedAction A.representation hA.1 K hK ((z : M) : Γ)).HasEigenvalue μ) :
    P ((HaarModulus.closedInverseHalfCharacter N hN M hMN (z : M) : ℂ) * μ) := by
  obtain ⟨x, hx⟩ := hμ.exists_hasEigenvector
  rw [Module.End.hasEigenvector_iff, Module.End.mem_eigenspace_iff] at hx
  have heigen := hx.1
  have hx0 := hx.2
  by_cases hμ0 : μ = 0
  · rw [hμ0, mul_zero]
    exact hP0
  let Q := (Aubert.General.normalizedJacquetFunctor N M hN hMN).obj A
  have hQ : Q.IsAdmissible :=
    Aubert.General.isAdmissible_normalizedJacquetFunctor_obj_of_iwahoriContraction
      N M Nbar hN hMN hbasis A hA
  let σ : Representation ℂ M (Jacquet.Localization.Coinvariants A.representation N 1) :=
    Langlands.twist (HaarModulus.closedInverseHalfCharacter N hN M hMN)
      (Jacquet.Localization.action A.representation N 1 M hMN
        (Jacquet.Localization.isInvariant_one N M hMN))
  have hσ : IsAdmissible σ := hQ
  let y := Jacquet.Localization.mk A.representation N 1 (x : A)
  have hy : y ≠ 0 := by
    intro hy
    have hm := jacquet_mk_ne_zero_of_compression_eigenvector A.representation hA.1
      K hK N M Nbar hMN ((z : M) : Γ) h hμ0 x hx0 heigen
    apply hm
    have ht := congrArg (Jacquet.Localization.trivialEquiv A.representation N M hMN) hy
    simpa only [y, map_zero, Jacquet.Localization.trivialEquiv_mk] using ht
  have hmk : Jacquet.mk A.representation N (A.representation ((z : M) : Γ) (x : A)) =
      μ • Jacquet.mk A.representation N (x : A) := by
    rw [← Jacquet.action_mk A.representation N M hMN (z : M)]
    rw [← mk_compressedAction_of_iwahoriContraction A.representation hA.1 hK h hMN x]
    simp only [heigen, SetLike.val_smul, map_smul]
  have hloc :
      Jacquet.Localization.mk A.representation N 1
          (A.representation ((z : M) : Γ) (x : A)) = μ • y := by
    apply (Jacquet.Localization.trivialEquiv A.representation N M hMN).injective
    rw [map_smul]
    change Jacquet.mk A.representation N
        (A.representation ((z : M) : Γ) (x : A)) =
      μ • Jacquet.mk A.representation N (x : A)
    exact hmk
  have hyeigen : σ (z : M) y =
      ((HaarModulus.closedInverseHalfCharacter N hN M hMN (z : M) : ℂ) * μ) • y := by
    change (HaarModulus.closedInverseHalfCharacter N hN M hMN (z : M) : ℂ) •
      Jacquet.Localization.mk A.representation N 1
        (A.representation ((z : M) : Γ) (x : A)) = _
    rw [hloc, smul_smul]
  obtain ⟨χ, hχ, hχz⟩ := exists_centralExponent_of_generalized_eigenvector σ hσ
    z ((HaarModulus.closedInverseHalfCharacter N hN M hMN (z : M) : ℂ) * μ) 1
    hy (by
      rw [pow_one]
      change σ (z : M) y -
        ((HaarModulus.closedInverseHalfCharacter N hN M hMN (z : M) : ℂ) * μ) • y = 0
      exact sub_eq_zero.mpr hyeigen)
  rw [← hχz]
  exact hbound χ hχ

end Predicate

section Decay

variable {G : Type uG} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

/-- **Uniform decay of the positive part on a tensor product.** On a representation `ρ` of
`G × G` isomorphic to an external tensor product `σ ⊠ τ`, let `C` be the first-factor
compression by an Iwahori contraction `b` of `H`. Suppose the compression eigenvalues of `b`
have modulus at most `c₀` on `σ`, and on `τ` modulus at most `c₀`, and at most `c₀ r₀` when
they have modulus `< c₀`. Given a dimension bound `D` and `r₀ < 1`, there are `J`, `K` and
`r < 1` such that: if the coefficients `c(Cʲ F)(b⁻ᵏ)` are at most `M' c₀^{j+k}` for `j, k < J`,
`n ≥ D`, and `s` is a right-finite function on `ℤ` equal to `k ↦ c₀⁻ᵏ c(Cⁿ F)(b⁻ᵏ)` on a right
half-line, then the positive part of `s` at `n` is at most `K M' c₀ⁿ rⁿ`. -/
theorem exists_coefficient_inl_pow_positivePart_decay (D : ℕ) {r₀ : ℝ} (hr₀0 : 0 ≤ r₀)
    (hr₀1 : r₀ < 1) :
    ∃ (J : ℕ) (Kc r : ℝ), 0 ≤ r ∧ r < 1 ∧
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
      (_hσb : ∀ μ, (compressedAction σ hσ H hH b).HasEigenvalue μ → ‖μ‖ ≤ c₀)
      (_hτb : ∀ μ, (compressedAction τ hτ H hH b).HasEigenvalue μ →
        ‖μ‖ ≤ c₀ ∧ (‖μ‖ < c₀ → ‖μ‖ ≤ c₀ * r₀)),
      Module.finrank ℂ (fixedVectors ρ (H.prod H).toSubgroup) ≤ D →
      ∀ (c : V →ₗ[ℂ] G → ℂ), (∀ (x : G × G) (v : V) (g : G), c (ρ x v) g = c v (x.2⁻¹ * g * x.1)) →
      ∀ (F : fixedVectors ρ (H.prod H).toSubgroup) (M' : ℝ),
      (∀ j < J, ∀ k < J,
        ‖c ((compressedAction (ρ.comp (MonoidHom.inl G G)) (isSmooth_comp_inl ρ hρ) H hH b ^ j)
            ⟨F, mem_fixedVectors_inl_of_mem_prod F.property⟩ : V) (b ^ k)⁻¹‖ ≤
          M' * c₀ ^ (j + k)) →
      ∀ n : ℕ, D ≤ n → ∀ s : Multiplicative ℤ → ℂ,
      HarishChandraSchwartz.IsRightFinite (MonoidHom.id (Multiplicative ℤ)).range s →
      ∀ k₀ : ℕ, (∀ k : ℕ, k₀ ≤ k → s (Multiplicative.ofAdd (k : ℤ)) = ((c₀ : ℂ) ^ k)⁻¹ *
        c ((compressedAction (ρ.comp (MonoidHom.inl G G)) (isSmooth_comp_inl ρ hρ) H hH b ^ n)
            ⟨F, mem_fixedVectors_inl_of_mem_prod F.property⟩ : V) (b ^ k)⁻¹) →
      ‖HarishChandraSchwartz.positivePart (MonoidHom.id (Multiplicative ℤ)) s
          (Multiplicative.ofAdd (n : ℤ))‖ ≤ Kc * M' * c₀ ^ n * r ^ n := by
  obtain ⟨J, Kc, r, hr0, hr1, hmain⟩ :=
    HarishChandraSchwartz.exists_positivePart_pow_decay.{uV} D hr₀0 hr₀1
  refine ⟨J, Kc, r, hr0, hr1, ?_⟩
  intro V _ _ V₁ _ _ V₂ _ _ ρ hρ σ τ hσ hτ e H hH _ _ N M Nbar b hb c₀ hc₀ hσb hτb hD c hc
    F M' hwin n hn s hs k₀ htail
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
  have hT₁ : ∀ μ, T₁.HasEigenvalue μ → ‖μ‖ ≤ c₀ := by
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
  have hT₂ : ∀ μ, T₂.HasEigenvalue μ → ‖μ‖ ≤ c₀ ∧ (‖μ‖ < c₀ → ‖μ‖ ≤ c₀ * r₀) := by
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
  exact hmain T₁ T₂ hD c₀ hc₀ hT₁ hT₂ ℓ F M'
    (fun j hj k hk => by rw [hkey]; exact hwin j hj k hk) n hn s hs k₀
    (fun k hk => by rw [hkey]; exact htail k hk)

end Decay

end Langlands.Jacquet

namespace Langlands.Plancherel

open Aubert.General Induction CompactInduction Jacquet

universe uG uI uV uJ

variable {G : Type uG} [Group G] [TopologicalSpace G] {P M U : Subgroup G}
  [LocallyCompactSpace G] [NonarchimedeanGroup G]
  [SecondCountableTopology G] [T2Space G] [MeasurableSpace G] [BorelSpace G]
  [LocallyCompactSpace P]
  (h : IsSemidirectDecomposition P M U) (hU : IsClosed (U : Set G))
  (hP : IsClosed (P : Set G)) (K : OpenSubgroup G) (hK : IsCompact (K : Set G))
  (hPK : ∀ g : G, ∃ p : P, ∃ k : K, g = (p : G) * (k : G))
  (hG : ∀ g : G, Measure.modularCharacter g = 1)
  (hδ : ∀ p : P, Measure.modularCharacter p =
    (HaarModulus.closedRestrictCharacter U hU P h.le_normalizer p : ℝ≥0))
  {I : Type uI} (ν : I → (M →* ℝ≥0ˣ))
  (π : IrreducibleAdmissibleRep.{0, uG, uV} (k := ℂ) (G := M))
  (hν : ∀ i, Continuous (ν i)) (hr : Continuous h.projection)
  (C : Subgroup M) [C.Normal] (hC : C ≤ Subgroup.center M)
  [MeasurableSpace (M ⧸ C)]
  (μ : Measure (M ⧸ C)) [μ.IsHaarMeasure]
  (hsq : IsSquareIntegrableModCentralSubgroup C hC π.obj.representation μ)
  {J : Type uJ} [Fintype J]
  (e : unitaryUnramifiedCharacters ν ≃* (J → Circle))

set_option hygiene false in
local notation "sec" => productInducedSmoothOrbitRepresentation h hU ν π K hP hK hν hr hPK e he

set_option hygiene false in
local notation "coefO" => unitaryOrbitCoefficientMap h hU hP K hK hPK hG hδ ν π hν hr C hC μ hsq e

set_option hygiene false in
local notation "fib" A:max =>
  (productInducedCoefficientObject h hU (A : UnitaryOrbitRepresentative ν π).val.obj)

set_option hygiene false in
local notation "indA" A:max =>
  ((normalizedInductionFunctor h hU).obj (A : UnitaryOrbitRepresentative ν π).val.obj)

set_option hygiene false in
local notation "indAc" A:max =>
  ((normalizedInductionFunctor h hU).obj (A : UnitaryOrbitRepresentative ν π).val.obj.contragredient)

include hG hδ in
/-- **Uniform decay of the positive part of compressed orbit coefficients.** Let `b` be an
Iwahori contraction of a compact open subgroup `H`, `c₀ > 0` and `0 ≤ θ < 1`. Suppose that at
every point of the unitary orbit the compression eigenvalues of `b` on `I(A)` have modulus at
most `c₀`, and those on `I(A^∨)` have modulus at most `c₀`, and at most `c₀ θ` when they have
modulus `< c₀`. Let `q` be a section fixed by `H` in both factors and `C` the first-factor
compression by `b`. Then there are `N₀`, `B` and `0 ≤ r < 1` such that for every orbit point
`ω` and every `n ≥ N₀`, every translation-finite function `s` on `ℤ` that equals
`k ↦ c₀⁻ᵏ E(Cⁿ q)_ω(b⁻ᵏ)` on a right half-line has positive part at most `B c₀ⁿ rⁿ` at `n`. -/
theorem exists_unitaryOrbitCoefficient_positivePart_bound
    (he : HasLaurentUnitaryCoordinates ν e) (hec : Continuous e)
    [CompactSpace (Induction.LeftQuotient P)]
    [CompactSpace (discreteSeriesOrbit C hC μ ν (discreteSeriesClass C hC μ π hsq))]
    (hcof : CompactOpenCofinal M)
    (H : OpenSubgroup G) (hH : IsCompact (H : Set G))
    {N L Nbar : Subgroup G} {b : G} (hb : IsIwahoriContraction H N L Nbar b)
    {θ : ℝ} (hθ0 : 0 ≤ θ) (hθ : θ < 1) (c₀ : ℝ) (hc₀ : 0 < c₀)
    (hσ : ∀ (A : UnitaryOrbitRepresentative ν π) (ev : ℂ),
      (compressedAction (indA A).representation (indA A).isSmooth H hH b).HasEigenvalue ev →
      ‖ev‖ ≤ c₀)
    (hτ : ∀ (A : UnitaryOrbitRepresentative ν π) (ev : ℂ),
      (compressedAction (indAc A).representation (indAc A).isSmooth H hH b).HasEigenvalue ev →
      ‖ev‖ ≤ c₀ ∧ (‖ev‖ < c₀ → ‖ev‖ ≤ c₀ * θ))
    (ρ₁ : Representation ℂ G (productInducedSmoothOrbitSections ν π e h hU K hP hK hν hr hPK))
    (hρ₁ : ρ₁ = (sec).comp (MonoidHom.inl G G)) (hρ₁s : IsSmooth ρ₁)
    (c : productInducedSmoothOrbitSections ν π e h hU K hP hK hν hr hPK →ₗ[ℂ]
      (discreteSeriesOrbit C hC μ ν (discreteSeriesClass C hC μ π hsq) → LocallyConstant G ℂ))
    (hc : c = coefO)
    (q : fixedVectors ρ₁ H.toSubgroup)
    (hq : ∀ k : H, (sec) (1, (k : G)) q.val = q.val) :
    ∃ (N₀ : ℕ) (B r : ℝ), 0 ≤ r ∧ r < 1 ∧
      ∀ (ω : discreteSeriesOrbit C hC μ ν (discreteSeriesClass C hC μ π hsq)) (n : ℕ),
        N₀ ≤ n → ∀ s : Multiplicative ℤ → ℂ,
        HarishChandraSchwartz.IsRightFinite (MonoidHom.id (Multiplicative ℤ)).range s →
        ∀ k₀ : ℕ, (∀ k : ℕ, k₀ ≤ k → s (Multiplicative.ofAdd (k : ℤ)) = ((c₀ : ℂ) ^ k)⁻¹ *
          c ((compressedAction ρ₁ hρ₁s H hH b ^ n) q).val ω (b ^ k)⁻¹) →
        ‖HarishChandraSchwartz.positivePart (MonoidHom.id (Multiplicative ℤ)) s
            (Multiplicative.ofAdd (n : ℤ))‖ ≤ B * c₀ ^ n * r ^ n := by
  classical
  subst hρ₁ hc
  set C₁ := compressedAction ((sec).comp (MonoidHom.inl G G)) hρ₁s H hH b with hC₁
  have hIA : ∀ A : UnitaryOrbitRepresentative ν π, (indA A).IsAdmissible :=
    fun A => normalizedInductionFunctor_obj_isAdmissible h hU hr A.val.obj A.val.property.2
  have hIAc : ∀ A : UnitaryOrbitRepresentative ν π, (indAc A).IsAdmissible :=
    fun A => normalizedInductionFunctor_obj_isAdmissible h hU hr _
      ((SmoothRep.isAdmissible_contragredient_iff hcof _).mpr A.val.property.2)
  let H' : OpenSubgroup G := H ⊓ K
  have hH'H : H' ≤ H := inf_le_left
  have hH'K : H' ≤ K := inf_le_right
  have hH' : IsCompact (H' : Set G) := by
    rw [OpenSubgroup.coe_inf]
    exact hH.inter_right K.isClosed
  have hfin' : ∀ A : UnitaryOrbitRepresentative ν π,
      FiniteDimensional ℂ (fixedVectors (fib A).representation (H'.prod H').toSubgroup) := by
    intro A
    have := (hIA A).2 H'
    have := (hIAc A).2 H'
    exact (finiteDimensional_fixedVectors_of_tensorEquiv _ _ (indA A).isSmooth (indAc A).isSmooth
      _ (fib A).isSmooth
      (normalizedProductInductionTensorEquiv h h hU hU A.val.obj A.val.obj.contragredient)
      H' hH').1
  set D := Module.finrank ℂ (fixedVectors (productInducedCompactRepresentation h K π.obj)
    (compactProductFixedSubgroup K H')) with hDdef
  have hD : ∀ A : UnitaryOrbitRepresentative ν π,
      Module.finrank ℂ (fixedVectors (fib A).representation (H.prod H).toSubgroup) ≤ D := by
    intro A
    have := hfin' A
    have hle : fixedVectors (fib A).representation (H.prod H).toSubgroup ≤
        fixedVectors (fib A).representation (H'.prod H').toSubgroup := by
      intro v hv x
      exact hv ⟨x.1, ⟨hH'H x.2.1, hH'H x.2.2⟩⟩
    exact (Submodule.finrank_mono hle).trans
      (finrank_fixedVectors_fiber_le ν π e h hU K hP hK hν hr hPK A H' hH'K).2
  obtain ⟨Jw, Kc, r, hr0, hr1, hmain⟩ :=
    exists_coefficient_inl_pow_positivePart_decay (G := G) D hθ0 hθ
  have hcont : ∀ j k : ℕ, Continuous (fun ω : discreteSeriesOrbit C hC μ ν
      (discreteSeriesClass C hC μ π hsq) => ‖coefO ((C₁ ^ j) q).val ω (b ^ k)⁻¹‖) :=
    fun j k => (continuous_unitaryOrbitCoefficient h hU hP K hK hPK hG hδ ν π hν hr e C hC μ hsq
      he hec ((C₁ ^ j) q).val (b ^ k)⁻¹).norm
  have hbdd : ∀ j k : ℕ, ∃ Bjk : ℝ, ∀ ω : discreteSeriesOrbit C hC μ ν
      (discreteSeriesClass C hC μ π hsq), ‖coefO ((C₁ ^ j) q).val ω (b ^ k)⁻¹‖ ≤ Bjk := by
    intro j k
    obtain ⟨Bjk, hB⟩ := (isCompact_range (hcont j k)).bddAbove
    exact ⟨Bjk, fun ω => hB ⟨ω, rfl⟩⟩
  choose Bf hBf using hbdd
  set M' : ℝ := ∑ j ∈ Finset.range Jw, ∑ k ∈ Finset.range Jw, |Bf j k| / c₀ ^ (j + k) with hM'
  refine ⟨D, Kc * M', r, hr0, hr1, ?_⟩
  intro ω n hn s hs k₀ htail
  obtain ⟨A, rfl⟩ := unitaryOrbitRepresentativeDiscreteSeriesOrbit_surjective ν π C hC μ hsq ω
  have hρA := (fib A).isSmooth
  have hqA : q.val.val A ∈ fixedVectors (fib A).representation (H.prod H).toSubgroup := by
    rintro ⟨⟨k1, k2⟩, hk⟩
    change (fib A).representation (k1, k2) (q.val.val A) = q.val.val A
    have h1 : (sec) (k1, 1) q.val = q.val := q.property ⟨k1, hk.1⟩
    have h2 : (sec) (1, k2) q.val = q.val := hq ⟨k2, hk.2⟩
    have hsplit : ((k1, k2) : G × G) = (k1, 1) * (1, k2) := by simp
    have h3 : (sec) (k1, k2) q.val = q.val := by
      rw [hsplit, map_mul, Module.End.mul_apply, h2, h1]
    exact congrArg (fun s => s.val A) h3
  let F : fixedVectors (fib A).representation (H.prod H).toSubgroup := ⟨q.val.val A, hqA⟩
  have hnat : ∀ j : ℕ, (((C₁ ^ j) q).val).val A =
      ((compressedAction ((fib A).representation.comp (MonoidHom.inl G G))
        (isSmooth_comp_inl _ hρA) H hH b ^ j)
        ⟨F, mem_fixedVectors_inl_of_mem_prod F.property⟩ : (fib A)) := by
    intro j
    have hm := LinearMap.congr_fun (compressedAction_pow_natural_map
      (hρ := hρ₁s) (hσ := isSmooth_comp_inl _ hρA) (K := H) (hK := hH)
      (g := b) (f := sectionEvalFirst h hU hP K hK hPK ν π hν hr e he A) (b := j)) q
    exact congrArg Subtype.val hm
  let cA : (fib A) →ₗ[ℂ] G → ℂ := (LocallyConstant.coeFnₗ ℂ).comp
    (unitaryOrbitRepresentativeCoefficientMap h hU hP K hK hPK hG hδ ν π hr A)
  have hcA : ∀ (x : G × G) (v : fib A) (g : G),
      cA ((fib A).representation x v) g = cA v (x.2⁻¹ * g * x.1) :=
    fun x v g => unitaryOrbitRepresentativeCoefficientMap_action h hU hP K hK hPK hG hδ ν π hr A
      x v g
  have hval : ∀ j k : ℕ, coefO ((C₁ ^ j) q).val
      (unitaryOrbitRepresentativeDiscreteSeriesOrbit ν π C hC μ hsq A) (b ^ k)⁻¹ =
      cA ((compressedAction ((fib A).representation.comp (MonoidHom.inl G G))
        (isSmooth_comp_inl _ hρA) H hH b ^ j)
        ⟨F, mem_fixedVectors_inl_of_mem_prod F.property⟩ : (fib A)) (b ^ k)⁻¹ := by
    intro j k
    rw [unitaryOrbitCoefficientMap_representative, ← hnat j]
    rfl
  have := (hIA A).2 H
  have := (hIAc A).2 H
  have hwin : ∀ j < Jw, ∀ k < Jw,
      ‖cA ((compressedAction ((fib A).representation.comp (MonoidHom.inl G G))
        (isSmooth_comp_inl _ hρA) H hH b ^ j)
        ⟨F, mem_fixedVectors_inl_of_mem_prod F.property⟩ : (fib A)) (b ^ k)⁻¹‖ ≤
        M' * c₀ ^ (j + k) := by
    intro j hj k hk
    rw [← hval]
    have hpos : 0 < c₀ ^ (j + k) := pow_pos hc₀ _
    have hterm : |Bf j k| / c₀ ^ (j + k) ≤ M' := by
      rw [hM']
      have hk' : |Bf j k| / c₀ ^ (j + k) ≤
          ∑ k' ∈ Finset.range Jw, |Bf j k'| / c₀ ^ (j + k') :=
        Finset.single_le_sum (f := fun k' => |Bf j k'| / c₀ ^ (j + k'))
          (fun k' _ => div_nonneg (abs_nonneg _) (pow_pos hc₀ _).le) (Finset.mem_range.mpr hk)
      exact hk'.trans (Finset.single_le_sum
        (f := fun j' => ∑ k' ∈ Finset.range Jw, |Bf j' k'| / c₀ ^ (j' + k'))
        (fun j' _ => Finset.sum_nonneg fun k' _ => div_nonneg (abs_nonneg _) (pow_pos hc₀ _).le)
        (Finset.mem_range.mpr hj))
    calc ‖coefO ((C₁ ^ j) q).val (unitaryOrbitRepresentativeDiscreteSeriesOrbit ν π C hC μ hsq A)
          (b ^ k)⁻¹‖ ≤ Bf j k := hBf j k _
      _ ≤ |Bf j k| := le_abs_self _
      _ = |Bf j k| / c₀ ^ (j + k) * c₀ ^ (j + k) := by field_simp
      _ ≤ M' * c₀ ^ (j + k) := mul_le_mul_of_nonneg_right hterm hpos.le
  exact hmain (fib A).representation hρA (indA A).representation (indAc A).representation
    (indA A).isSmooth (indAc A).isSmooth
    (normalizedProductInductionTensorEquiv h h hU hU A.val.obj A.val.obj.contragredient)
    H hH hb c₀ hc₀ (hσ A) (hτ A) (hD A) cA hcA F M' hwin n hn s hs k₀
    (fun k hk => by rw [htail k hk, hval])

end Langlands.Plancherel
