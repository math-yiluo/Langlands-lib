import Langlands.Endoscopy.Tempered.WeilTransferStatement

/-! # Orthogonal decomposition and the regular transfer coefficient -/

noncomputable section
namespace Langlands.Endoscopy.Tempered
open HarmonicAnalysis LocalClassField Theta

private theorem sign_inv (s : ℤˣ) : (((s : ℤ) : ℂ))⁻¹ = ((s : ℤ) : ℂ) := by
  rcases Int.units_eq_one_or s with h | h <;> simp [h]

/-- Diagonalizing the plane gives the reciprocal of the normalized index. -/
theorem normPlaneCharacter_index {K : Type} [Field K] [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K] [NeZero (2 : K)] (χ : UnitaryAdditiveCharacter K) (d : Kˣ) :
    IsCharacterOfSecondDegree (normPlaneCharacter χ d) ∧
    weilIndex (normPlaneCharacter χ d) = (normalizedWeilIndex d χ)⁻¹ := by
  have := compactOpenExhaustion_of_finiteDimensional K K
  have := secondCountableTopology_of_finiteDimensional K K
  have := locallyCompactSpace_of_finiteDimensional K K
  have he : normPlaneCharacter χ d = fun x : K × K =>
      χ.complex (((1 : Kˣ) : K) * x.1 ^ 2) * χ.complex (((-d : Kˣ) : K) * x.2 ^ 2) := by
    funext x
    simp only [normPlaneCharacter, Units.val_one, one_mul, Units.val_neg, neg_mul,
      ← AddChar.map_add_eq_mul, sub_eq_add_neg]
  rw [he]
  have h₁ := isCharacterOfSecondDegree_mul_sq χ 1
  have h₂ := isCharacterOfSecondDegree_mul_sq χ (-d)
  refine ⟨h₁.prod h₂, ?_⟩
  rw [weilIndex_prod h₁ h₂, ← weilIndexOne_scale, ← weilIndexOne_scale,
    UnitaryAdditiveCharacter.scale_one, weilIndexOne_scale_neg, normalizedWeilIndex, inv_div,
    div_eq_mul_inv]

/-- Hilbert-symbol scaling, including orthogonal sums over different fields. -/
theorem rootRescalingLaw : RootRescalingLaw := by
  intro X _ _ f g s h
  induction h with
  | same hf => exact ⟨hf, hf, by simp⟩
  | plane χ d b =>
    obtain ⟨hf, he⟩ := normPlaneCharacter_index χ d
    obtain ⟨hg, he'⟩ := normPlaneCharacter_index (χ.scale b) d
    exact ⟨hf, hg, by rw [he, he', normalizedWeilIndex_scale, mul_inv, sign_inv]⟩
  | orthogonal _ _ h₁ h₂ =>
    obtain ⟨hf, hg, he⟩ := h₁
    obtain ⟨hf', hg', he'⟩ := h₂
    refine ⟨hf.prod hf', hg.prod hg', ?_⟩
    rw [weilIndex_prod hg hg', weilIndex_prod hf hf', he, he', Units.val_mul, Int.cast_mul]
    ring
  | coordinates e e' _ h =>
    obtain ⟨hf, hg, he⟩ := h
    exact ⟨hf.comp_addEquiv e, hg.comp_addEquiv e', by
      rw [weilIndex_comp_addEquiv hg, weilIndex_comp_addEquiv hf, he]⟩

section
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] (ψ : UnitaryAdditiveCharacter F)
    {V S R : Type} [AddCommGroup V] [Module F V] [FiniteDimensional F V]
    [TopologicalSpace V] [IsModuleTopology F V]
    [AddCommGroup S] [Module F S] [FiniteDimensional F S] [TopologicalSpace S]
    [IsModuleTopology F S]
    [AddCommGroup R] [Module F R] [FiniteDimensional F R] [TopologicalSpace R]
    [IsModuleTopology F R]

/-- Splitting the half diagonal into toral and root terms. -/
theorem halfDiagonal_index_sum (β : LinearMap.BilinForm F V)
    (qS : QuadraticForm F S) (q : QuadraticForm F R) (e : V ≃ₜ+ S × R)
    (h : ∀ x, β x x / 2 = qS (e x).1 + q (e x).2)
    (hs : IsCharacterOfSecondDegree (fun x => ψ.complex (qS x)))
    (hr : IsCharacterOfSecondDegree (fun x => ψ.complex (q x))) :
    weilIndex (halfDiagonal ψ β) =
      weilIndex (fun x => ψ.complex (qS x)) * weilIndex (fun x => ψ.complex (q x)) := by
  have := IsModuleTopology.isTopologicalAddGroup F V
  have := locallyCompactSpace_of_finiteDimensional F V
  have := secondCountableTopology_of_finiteDimensional F V
  have := compactOpenExhaustion_of_finiteDimensional F V
  have := t2Space_of_finiteDimensional F V
  have := IsModuleTopology.isTopologicalAddGroup F S
  have := locallyCompactSpace_of_finiteDimensional F S
  have := secondCountableTopology_of_finiteDimensional F S
  have := compactOpenExhaustion_of_finiteDimensional F S
  have := t2Space_of_finiteDimensional F S
  have := IsModuleTopology.isTopologicalAddGroup F R
  have := locallyCompactSpace_of_finiteDimensional F R
  have := secondCountableTopology_of_finiteDimensional F R
  have := compactOpenExhaustion_of_finiteDimensional F R
  have := t2Space_of_finiteDimensional F R
  have : CompactOpenExhaustion (S × R) := CompactOpenExhaustion.prod
  rw [← weilIndex_prod hs hr, ← weilIndex_comp_addEquiv (hs.prod hr) e]
  congr 1
  funext x
  rw [halfDiagonal, h, AddChar.map_add_eq_mul]

end

private theorem cancelSigns (t u v : ℂ) (ht : t ≠ 0) (a b : ℤˣ)
    (ε Δ : ℂ) (hΔ : Δ ≠ 0) :
    (t * (u * (((a * b : ℤˣ) : ℤ) : ℂ))) / (t * (v * ((a : ℤ) : ℂ))) *
        normalizedNilpotentFactor (ε * (((b : ℤ) : ℂ) * Δ)) Δ 1 = u / v * ε := by
  rw [normalizedNilpotentFactor, mul_one, ← mul_assoc ε, mul_div_cancel_right₀ _ hΔ,
    mul_div_mul_left _ _ ht, Units.val_mul, Int.cast_mul, mul_comm ((a : ℤ) : ℂ), ← mul_assoc u]
  have ha : ((a : ℤ) : ℂ) ≠ 0 := by rcases Int.units_eq_one_or a with h | h <;> simp [h]
  rw [mul_div_mul_right _ _ ha, mul_div_right_comm, mul_mul_mul_comm,
    ← Int.cast_mul, ← Units.val_mul, Int.units_mul_self, Units.val_one, Int.cast_one, mul_one]

theorem weilTransfer : WeilTransferStatement := by
  refine ⟨rootRescalingLaw, ?_⟩
  intro F _ _ _ _ _ ψ V V' S R R' _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
    β β' qS q Q q' Q' e e' a b εS εT εT' Δw Δs Δopp hS h h' hq hq' hΔ hw hd
  have hs := isCharacterOfSecondDegree_quadraticForm ψ.continuous_complex ψ.norm_complex
    ψ.complex_ne_one qS hS
  have := IsModuleTopology.isTopologicalAddGroup F S
  have := locallyCompactSpace_of_finiteDimensional F S
  have := secondCountableTopology_of_finiteDimensional F S
  have := compactOpenExhaustion_of_finiteDimensional F S
  obtain ⟨_, hr, he⟩ := rootRescalingLaw hq
  obtain ⟨_, hr', he'⟩ := rootRescalingLaw hq'
  intro γ γ' c
  have hc : c = γ / γ' * ((εT ψ : ℂ) / (εT' ψ : ℂ)) := by
    unfold c fourierTransferFactor
    rw [halfDiagonal_index_sum ψ β qS q e h hs hr, halfDiagonal_index_sum ψ β' qS q' e' h' hs hr',
      he, he', hw, hd]
    exact cancelSigns _ γ γ' (weilIndex_ne_zero hs) a b _ _ hΔ
  refine ⟨hc, ?_⟩
  intro hK hK'
  rw [hc, hK, hK']
  field_simp

end Langlands.Endoscopy.Tempered
