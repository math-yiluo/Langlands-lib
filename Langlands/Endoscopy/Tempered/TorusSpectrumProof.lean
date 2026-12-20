import Langlands.Endoscopy.Tempered.TorusSpectrumStatement

noncomputable section
namespace Langlands.Endoscopy.Tempered
open Module CartanLines
namespace TorusAction

private theorem traceNegRev (n : ℕ) :
    LinearMap.trace ℂ _ (unitary n) = -((n % 2 : ℕ) : ℂ) := by
  rw [LinearMap.trace_eq_matrix_trace ℂ (Pi.basisFun ℂ (Fin n))]
  have diag (i : Fin n) :
      LinearMap.toMatrix (Pi.basisFun ℂ (Fin n)) (Pi.basisFun ℂ (Fin n)) (unitary n) i i =
        if i.rev = i then (-1 : ℂ) else 0 := by
    by_cases hi : i.rev = i <;> simp [unitary, hi]
  simp only [Matrix.trace, Matrix.diag, diag]
  by_cases h : n % 2 = 0
  · rw [h, Nat.cast_zero, neg_zero]
    exact Finset.sum_eq_zero fun i _ => ite_eq_right (by
      intro he
      have hv := congrArg Fin.val he
      rw [Fin.val_rev] at hv
      omega)
  let j : Fin n := ⟨n / 2, by omega⟩
  have hj : j.rev = j := by apply Fin.ext; rw [Fin.val_rev]; dsimp [j]; omega
  rw [Finset.sum_eq_single_of_mem j (Finset.mem_univ j), ite_eq_left hj,
    show n % 2 = 1 from by omega, Nat.cast_one]
  intro i _ hi
  refine ite_eq_right fun he => hi (Fin.ext ?_)
  have hv := congrArg Fin.val he
  rw [Fin.val_rev] at hv
  dsimp [j]
  omega

variable {F W : Type} [Field F] [AddCommGroup W] [Module ℂ W]
  {C : CartanLines F} {σ : End ℂ W}

private theorem invariants (h : TorusAction C σ) :
    Function.Involutive σ ∧ finrank ℂ W = C.trivial + (C.quadratic + C.middle) ∧
    LinearMap.trace ℂ W σ = (C.trivial : ℂ) - ↑(C.quadratic + C.middle) := by
  induction h with
  | split n =>
    refine ⟨fun x => rfl, ?_, ?_⟩ <;> simp [CartanLines.split, LinearMap.trace_id]
  | even m a =>
    refine ⟨fun x => ?_, ?_, ?_⟩
    · simp [orthogonal]
    · simp [evenSO, finrank_prod]
    · simp [orthogonal, evenSO, LinearMap.trace_prodMap', LinearMap.trace_id, sub_eq_add_neg]
  | unitaryPair n a =>
    refine ⟨fun x => ?_, ?_, ?_⟩
    · ext i; simp [unitary]
    · simp only [finrank_pi, Fintype.card_fin, CartanLines.unitary]; omega
    · rw [traceNegRev]; simp [CartanLines.unitary]
  | transport e _ ih =>
    obtain ⟨hσ, hd, ht⟩ := ih
    refine ⟨fun x => ?_, e.finrank_eq.symm.trans hd, ?_⟩
    · simp [LinearEquiv.conj_apply, hσ _]
    · rw [LinearMap.trace_conj', ht]

private theorem dimensions [FiniteDimensional ℂ W] (h : TorusAction C σ) :
    finrank ℂ (End.eigenspace σ 1) = C.trivial ∧
    finrank ℂ (End.eigenspace σ (-1)) = C.quadratic + C.middle := by
  obtain ⟨hi, hd, ht⟩ := h.invariants
  have hp : LinearMap.IsProj (End.eigenspace σ 1) ((2 : ℂ)⁻¹ • (LinearMap.id + σ)) := by
    constructor
    · intro x
      simp [hi x, add_comm]
    · intro x hx
      simp only [End.mem_eigenspace_iff, one_smul] at hx
      simp only [LinearMap.smul_apply, LinearMap.add_apply, LinearMap.id_apply, hx]
      rw [← two_smul ℂ x, inv_smul_smul₀ two_ne_zero]
  have hm : LinearMap.IsProj (End.eigenspace σ (-1)) ((2 : ℂ)⁻¹ • (LinearMap.id - σ)) := by
    constructor
    · intro x
      simp [hi x]
    · intro x hx
      simp only [End.mem_eigenspace_iff, neg_one_smul] at hx
      simp only [LinearMap.smul_apply, LinearMap.sub_apply, LinearMap.id_apply, hx, sub_neg_eq_add]
      rw [← two_smul ℂ x, inv_smul_smul₀ two_ne_zero]
  constructor
  · apply Nat.cast_injective (R := ℂ)
    rw [← hp.trace, map_smul, map_add, LinearMap.trace_id, ht, hd, Nat.cast_add, smul_eq_mul]
    ring
  · apply Nat.cast_injective (R := ℂ)
    rw [← hm.trace, map_smul, map_sub, LinearMap.trace_id, ht, hd, Nat.cast_add, smul_eq_mul]
    ring

end TorusAction

open HarmonicAnalysis LocalClassField LocalFactor.PadicAbelian

private theorem spectral_eq {p : ℕ} [Fact p.Prime] {F : PadicField.{0} p}
    (T : F.TopologicalData) (ψ : @UnitaryAdditiveCharacter F.Carrier _ T.topology)
    (μ : SelfDualHaar T ψ) {C : CartanLines F.Carrier} {W : Type} [AddCommGroup W]
    [Module ℂ W] [FiniteDimensional ℂ W] {σ : End ℂ W} (h : TorusAction C σ) :
    spectralTate T ψ μ C.a σ = tateProduct T ψ μ C := by
  obtain ⟨hp,hm⟩ := h.dimensions
  simp only [spectralTate, tateProduct, hp, hm]

theorem torusSpectrum : TorusSpectrumStatement := by
  intro p _ F T
  let : CharZero F.Carrier := Algebra.charZero_of_charZero (Padic p) F.Carrier
  let := T.topology
  let := T.valuativeRel
  let := T.localField
  intro ψ μ C W _ _ _ σ h
  obtain ⟨hp,hm⟩ := h.dimensions
  refine ⟨h.invariants.1, hp, hm, spectral_eq T ψ μ h, ?_⟩
  intro C₁ C₂ W₁ W₂ _ _ _ _ _ _ σ₁ σ₂ h₁ h₂ Q G Δ he t δ
  rw [spectral_eq T ψ μ h, spectral_eq T ψ μ h₁, spectral_eq T ψ μ h₂] at he
  constructor
  · exact Units.ne_zero _
  · rw [← he]
    unfold splittingWeight Outer.WhittakerFactors.weight
    cases Δ.prime <;> simp [mul_assoc]

end Langlands.Endoscopy.Tempered
