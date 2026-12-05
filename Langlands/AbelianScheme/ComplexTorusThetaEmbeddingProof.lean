import Langlands.AbelianScheme.ComplexTorusThetaEmbeddingStatement
import Langlands.AbelianScheme.ThetaFunctions.FiniteDimensional
import Langlands.AbelianScheme.ThetaFunctions.Immersion

/-! # Projective embedding of a polarized complex torus by theta functions

For a full lattice `Λ` in `ℂ^d` with an integral Riemann form, a basis `θ₀, …, θ_N` of the
theta functions of `3 H`, where `H` is the hermitian form of the Riemann form, has the four
properties of `ComplexTorusThetaEmbeddingStatement`. -/

noncomputable section
set_option autoImplicit false

namespace Langlands.AbelianScheme

open Complex

namespace ThetaForm

variable {d : ℕ} {Λ : Submodule ℤ (Fin d → ℂ)} (H : ThetaForm Λ)

/-- The value of a theta function is the combination of the values of a basis with the
coordinates of the function. -/
theorem apply_eq_sum_repr {ι : Type*} [Fintype ι] (b : Module.Basis ι ℂ H.thetaSpace)
    {f : (Fin d → ℂ) → ℂ} (hf : f ∈ H.thetaSpace) (z : Fin d → ℂ) :
    f z = ∑ i, b.repr ⟨f, hf⟩ i * (b i : (Fin d → ℂ) → ℂ) z := by
  have h := congrArg (fun ψ : H.thetaSpace => (ψ : (Fin d → ℂ) → ℂ) z) (b.sum_repr ⟨f, hf⟩)
  simp only [Submodule.coe_sum, Finset.sum_apply, Submodule.coe_smul, Pi.smul_apply,
    smul_eq_mul] at h
  exact h.symm

/-- A basis `θ₀, …, θ_N` of the theta functions of `3 H` has no common zero, has proportional
values exactly at points congruent modulo `Λ`, and separates tangent vectors. Its coordinates
all transform by the factor of `3 H`. -/
theorem exists_embedding_with_factor [DiscreteTopology Λ] [IsZLattice ℝ Λ] :
    ∃ (N : ℕ) (θ : (Fin d → ℂ) → Fin (N + 1) → ℂ),
      Differentiable ℂ θ ∧ (∀ z, θ z ≠ 0) ∧
      (∀ z w, (∃ c : ℂ, θ w = c • θ z) ↔ z - w ∈ Λ) ∧
      (∀ (z v : Fin d → ℂ) (c : ℂ), fderiv ℂ θ z v = c • θ z → v = 0) ∧
      ∀ u ∈ Λ, ∀ z, θ (z + u) = (H.scale 3 three_ne_zero).factor u z • θ z := by
  let H₃ := H.scale 3 three_ne_zero
  have : FiniteDimensional ℂ H₃.thetaSpace := H₃.finiteDimensional_thetaSpace
  obtain ⟨φ₀, hφ₀, hφ₀0⟩ := H.exists_mem_scale_three_ne_zero 0
  have hpos : 0 < Module.finrank ℂ H₃.thetaSpace :=
    Module.finrank_pos_iff_exists_ne_zero.2 ⟨⟨φ₀, hφ₀⟩, fun h => hφ₀0 (by
      rw [show φ₀ = 0 from congrArg Subtype.val h]
      rfl)⟩
  obtain ⟨N, hN⟩ : ∃ N, Module.finrank ℂ H₃.thetaSpace = N + 1 :=
    ⟨Module.finrank ℂ H₃.thetaSpace - 1, by omega⟩
  let b := Module.finBasisOfFinrankEq ℂ H₃.thetaSpace hN
  have hb : ∀ i, Differentiable ℂ (b i : (Fin d → ℂ) → ℂ) ∧
      ∀ u ∈ Λ, ∀ z, (b i : (Fin d → ℂ) → ℂ) (z + u) =
        H₃.factor u z * (b i : (Fin d → ℂ) → ℂ) z :=
    fun i => H₃.mem_thetaSpace.1 (b i).2
  refine ⟨N, fun z i => (b i : (Fin d → ℂ) → ℂ) z, differentiable_pi.2 fun i => (hb i).1,
    fun z hz => ?_, fun z w => ⟨fun ⟨c, hc⟩ => ?_, fun hzw => ?_⟩, fun z v c hc => ?_,
    fun u hu z => funext fun i => (hb i).2 u hu z⟩
  · -- No common zero.
    obtain ⟨φ, hφ, hφz⟩ := H.exists_mem_scale_three_ne_zero z
    apply hφz
    rw [H₃.apply_eq_sum_repr b hφ z]
    exact Finset.sum_eq_zero fun i _ => by
      rw [show (b i : (Fin d → ℂ) → ℂ) z = 0 from congrFun hz i, mul_zero]
  · -- Proportional values force congruence modulo `Λ`.
    have hw : ∀ φ ∈ H₃.thetaSpace, φ w = c * φ z := fun φ hφ => by
      rw [H₃.apply_eq_sum_repr b hφ w, H₃.apply_eq_sum_repr b hφ z, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      have hci := congrFun hc i
      simp only [Pi.smul_apply, smul_eq_mul] at hci
      rw [hci]
      ring
    rw [← neg_sub]
    exact neg_mem (H.sub_mem_of_forall_eq_mul hw)
  · -- Congruent points have proportional values.
    have hu : w - z ∈ Λ := by
      rw [← neg_sub]
      exact neg_mem hzw
    refine ⟨H₃.factor (w - z) z, funext fun i => ?_⟩
    have hi := (hb i).2 (w - z) hu z
    rw [show z + (w - z) = w by abel] at hi
    simp only [Pi.smul_apply, smul_eq_mul]
    exact hi
  · -- Separation of tangent vectors.
    have hderiv : fderiv ℂ (fun z i => (b i : (Fin d → ℂ) → ℂ) z) z =
        ContinuousLinearMap.pi fun i => fderiv ℂ (b i : (Fin d → ℂ) → ℂ) z :=
      fderiv_pi fun i => (hb i).1 z
    rw [hderiv] at hc
    have hi : ∀ i, fderiv ℂ (b i : (Fin d → ℂ) → ℂ) z v = c * (b i : (Fin d → ℂ) → ℂ) z :=
      fun i => by
        have hci := congrFun hc i
        simpa using hci
    refine H.eq_zero_of_forall_fderiv_eq_mul (z₀ := z) (c := c) fun φ hφ => ?_
    have hφfun : φ = fun x => ∑ i, b.repr ⟨φ, hφ⟩ i * (b i : (Fin d → ℂ) → ℂ) x :=
      funext fun x => H₃.apply_eq_sum_repr b hφ x
    have hD : HasFDerivAt (fun x => ∑ i, b.repr ⟨φ, hφ⟩ i * (b i : (Fin d → ℂ) → ℂ) x)
        (∑ i, b.repr ⟨φ, hφ⟩ i • fderiv ℂ (b i : (Fin d → ℂ) → ℂ) z) z :=
      HasFDerivAt.fun_sum fun i _ => ((hb i).1 z).hasFDerivAt.const_mul _
    rw [H₃.apply_eq_sum_repr b hφ z]
    conv_lhs => rw [hφfun, hD.fderiv]
    simp only [sum_apply, smul_apply, smul_eq_mul, hi, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring

include H in
/-- The projective embedding properties of a theta basis. -/
theorem exists_embedding [DiscreteTopology Λ] [IsZLattice ℝ Λ] :
    ∃ (N : ℕ) (θ : (Fin d → ℂ) → Fin (N + 1) → ℂ),
      Differentiable ℂ θ ∧ (∀ z, θ z ≠ 0) ∧
      (∀ z w, (∃ c : ℂ, θ w = c • θ z) ↔ z - w ∈ Λ) ∧
      ∀ (z v : Fin d → ℂ) (c : ℂ), fderiv ℂ θ z v = c • θ z → v = 0 := by
  obtain ⟨N, θ, hθ, hθ0, hθΛ, hθimm, _⟩ := H.exists_embedding_with_factor
  exact ⟨N, θ, hθ, hθ0, hθΛ, hθimm⟩

end ThetaForm

/-- **Lefschetz's embedding theorem.** A basis of the theta functions of `3 H`, for the
hermitian form `H` of an integral Riemann form, embeds the complex torus into projective
space. -/
theorem complexTorusThetaEmbedding : ComplexTorusThetaEmbeddingStatement :=
  fun _ _ _ _ R => (ThetaForm.ofRiemann R).exists_embedding

end Langlands.AbelianScheme
