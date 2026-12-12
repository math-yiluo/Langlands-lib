import Langlands.BaseChange.Unitary.SimilitudeCompactCharacterProjectorStatement
import Langlands.Representation.Archimedean.CompactCharacterIntertwiner
import Langlands.Representation.CompactSchurAveragingProof

/-! # Compact character projector identities -/

noncomputable section

open MeasureTheory Langlands.Archimedean
open scoped ComplexConjugate

set_option autoImplicit false

namespace Langlands.BaseChange.Unitary

variable {K : Type*} [Group K] [TopologicalSpace K] {d e : ℕ}
  (ρ : _root_.Representation ℂ K (Fin d → ℂ))
  (τ : _root_.Representation ℂ K (Fin e → ℂ))

/-- The trace in the standard basis of the coordinate space. -/
private theorem trace_coordinates {m : ℕ} (T : Module.End ℂ (Fin m → ℂ)) :
    LinearMap.trace ℂ (Fin m → ℂ) T = ∑ i, T (Pi.single i 1) i := by
  rw [LinearMap.trace_eq_matrix_trace ℂ (Pi.basisFun ℂ (Fin m))]
  simp [Matrix.trace]

/-- Continuity of the matrix coefficients implies joint continuity of the action. -/
theorem continuous_compactCharacterAction
    (hρ : ∀ i j, Continuous (fun x : K => ρ x (Pi.single i 1) j)) :
    Continuous (fun p : K × (Fin d → ℂ) => ρ p.1 p.2) := by
  have hm : Continuous (fun x : K => LinearMap.toMatrix' (ρ x)) :=
    continuous_pi fun j => continuous_pi fun i => by
      simpa only [LinearMap.toMatrix'_apply] using hρ i j
  simpa only [Function.comp_def, LinearMap.toMatrix'_mulVec] using
    (hm.comp continuous_fst).matrix_mulVec
      (continuous_snd : Continuous (Prod.snd : K × (Fin d → ℂ) → Fin d → ℂ))

/-- For a jointly continuous action the character is continuous. -/
theorem continuous_representationTrace
    (hρ : Continuous (fun p : K × (Fin d → ℂ) => ρ p.1 p.2)) :
    Continuous (fun x : K => LinearMap.trace ℂ (Fin d → ℂ) (ρ x)) := by
  simp only [trace_coordinates]
  exact continuous_finsetSum _ fun i _ =>
    (continuous_apply i).comp (hρ.comp (continuous_id.prodMk continuous_const))

/-- For a jointly continuous action the compact character projector is continuous. -/
theorem continuous_compactCharacterKernel
    (hρ : Continuous (fun p : K × (Fin d → ℂ) => ρ p.1 p.2)) :
    Continuous (compactCharacterKernel ρ) :=
  continuous_const.mul (continuous_star.comp (continuous_representationTrace ρ hρ))

omit [TopologicalSpace K] in
/-- An irreducibility condition in terms of invariant submodules of a nonzero coordinate space. -/
theorem isIrreducible_of_invariantSubmodules (hd : 0 < d)
    (h : ∀ P : Submodule ℂ (Fin d → ℂ),
      (∀ x y, y ∈ P → ρ x y ∈ P) → P = ⊥ ∨ P = ⊤) : ρ.IsIrreducible := by
  have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  have : Nontrivial (Subrepresentation ρ) :=
    ⟨⟨⊥, ⊤, fun e => bot_ne_top (congrArg Subrepresentation.toSubmodule e)⟩⟩
  change IsSimpleOrder (Subrepresentation ρ)
  refine ⟨fun P => ?_⟩
  rcases h P.toSubmodule (fun x _ hy => P.apply_mem_toSubmodule x hy) with hP | hP
  · exact Or.inl (Subrepresentation.toSubmodule_injective hP)
  · exact Or.inr (Subrepresentation.toSubmodule_injective hP)

omit [TopologicalSpace K] in
/-- Equivalent representations have equal dimension-normalized character kernels. -/
theorem compactCharacterKernel_eq_of_equiv (u : τ.Equiv ρ) :
    compactCharacterKernel τ = compactCharacterKernel ρ := by
  have hd : e = d := by simpa using u.toLinearEquiv.finrank_eq
  funext x
  have hu : u.toLinearEquiv.conj (τ x) = ρ x := by
    apply LinearMap.ext
    intro w
    obtain ⟨v, rfl⟩ := u.toLinearEquiv.surjective w
    change u.toLinearEquiv (τ x (u.toLinearEquiv.symm (u.toLinearEquiv v))) =
      ρ x (u.toLinearEquiv v)
    rw [LinearEquiv.symm_apply_apply]
    exact u.toIntertwiningMap.isIntertwining τ ρ x v
  unfold compactCharacterKernel
  rw [← hu, LinearMap.trace_conj']
  exact congrArg (fun m : ℕ => (m : ℂ) * star (LinearMap.trace ℂ (Fin e → ℂ) (τ x))) hd

private def boundedRepresentation : K →* ((Fin d → ℂ) →L[ℂ] (Fin d → ℂ)) :=
  (Module.End.toContinuousLinearMap (Fin d → ℂ)).toMonoidHom.comp ρ

variable (hρ : Continuous (fun p : K × (Fin d → ℂ) => ρ p.1 p.2))
  (hτ : Continuous (fun p : K × (Fin e → ℂ) => τ p.1 p.2))

include hρ in
private theorem continuous_boundedRepresentation :
    IsContinuousRepresentation (boundedRepresentation ρ) :=
  hρ

include hτ in
private theorem continuous_linearCoefficient (ℓ : (Fin e → ℂ) →ₗ[ℂ] ℂ) (w : Fin e → ℂ) :
    Continuous (fun x : K => ℓ (τ x w)) :=
  ℓ.continuous_of_finiteDimensional.comp (hτ.comp (continuous_id.prodMk continuous_const))

variable [IsTopologicalGroup K] [CompactSpace K] [MeasurableSpace K] [BorelSpace K]
  (ν : Measure K) [IsProbabilityMeasure ν] [ν.IsMulLeftInvariant]

include hρ in
private theorem weightedAction_self (hr : ρ.IsIrreducible) (v : Fin d → ℂ) :
    (d : ℂ) • (∫ x, LinearMap.trace ℂ (Fin d → ℂ) (ρ x⁻¹) • ρ x v ∂ν) = v := by
  let b := Pi.basisFun ℂ (Fin d)
  let σ := boundedRepresentation ρ
  have hσ := continuous_boundedRepresentation ρ hρ
  have hc := continuous_linearCoefficient ρ hρ
  change (d : ℂ) • (∫ x, LinearMap.trace ℂ (Fin d → ℂ) (ρ x⁻¹) • σ x v ∂ν) = v
  rw [← sum_compactCharacterIntertwiner ν σ hσ ρ hc b v, Finset.smul_sum]
  have hrank (i : Fin d) :
      (d : ℂ) • compactCharacterIntertwiner ν σ hσ ρ hc (b.coord i) v (b i) =
        b.coord i v • b i := by
    let T := (b.coord i).smulRight v
    have hs := Langlands.Representation.compactSchurAveraging K d ρ hρ hr ν T (b i)
    rw [← show LinearMap.trace ℂ (Fin d → ℂ) T = Matrix.trace (LinearMap.toMatrix' T) from
      LinearMap.trace_eq_matrix_trace ℂ b T, LinearMap.trace_smulRight] at hs
    change (d : ℂ) • (∫ x, b.coord i (ρ x⁻¹ (b i)) • ρ x v ∂ν) = _
    simpa only [T, LinearMap.smulRight_apply, map_smul] using hs
  simp_rw [hrank]
  exact b.sum_repr v

omit [IsProbabilityMeasure ν] in
include hρ hτ in
private theorem weightedAction_inequivalent [IsFiniteMeasure ν]
    (hr : ρ.IsIrreducible) (ht : τ.IsIrreducible)
    (hne : IsEmpty (τ.Equiv ρ)) (v : Fin d → ℂ) :
    (∫ x, LinearMap.trace ℂ (Fin e → ℂ) (τ x⁻¹) • ρ x v ∂ν) = 0 := by
  let b := Pi.basisFun ℂ (Fin e)
  let σ := boundedRepresentation ρ
  have hσ := continuous_boundedRepresentation ρ hρ
  have hc := continuous_linearCoefficient τ hτ
  let := hr
  let := ht
  change (∫ x, LinearMap.trace ℂ (Fin e → ℂ) (τ x⁻¹) • σ x v ∂ν) = 0
  rw [← sum_compactCharacterIntertwiner ν σ hσ τ hc b v]
  refine Finset.sum_eq_zero fun i _ => ?_
  let T := compactCharacterIntertwiner ν σ hσ τ hc (b.coord i) v
  let I : τ.IntertwiningMap ρ :=
    T.intertwiningMap_of_isIntertwiningMap τ ρ
      (compactCharacterIntertwiner_apply_action ν σ hσ τ hc (b.coord i) v)
  have hzero := (_root_.Representation.IsIrreducible.bijective_or_eq_zero I).resolve_left
    (fun h => hne.false (I.ofBijective h))
  exact congrArg (fun A : τ.IntertwiningMap ρ => A (b i)) hzero

omit [IsProbabilityMeasure ν] [ν.IsMulLeftInvariant] in
include hρ hτ in
private theorem integral_trace_product [IsFiniteMeasure ν] (y : K) :
    (∫ x, LinearMap.trace ℂ (Fin d → ℂ) (ρ (y * x)) *
        LinearMap.trace ℂ (Fin e → ℂ) (τ x⁻¹) ∂ν) =
      ∑ i, ρ y (∫ x, LinearMap.trace ℂ (Fin e → ℂ) (τ x⁻¹) •
        ρ x (Pi.single i 1) ∂ν) i := by
  let F (i : Fin d) (x : K) :=
    LinearMap.trace ℂ (Fin e → ℂ) (τ x⁻¹) • ρ x (Pi.single i 1)
  have hF (i : Fin d) : Continuous (F i) :=
    ((continuous_representationTrace τ hτ).comp continuous_inv).smul
      (hρ.comp (continuous_id.prodMk continuous_const))
  let A (i : Fin d) : (Fin d → ℂ) →L[ℂ] ℂ :=
    (ContinuousLinearMap.proj i).comp (ρ y).toContinuousLinearMap
  have hsum (x : K) : LinearMap.trace ℂ (Fin d → ℂ) (ρ (y * x)) *
      LinearMap.trace ℂ (Fin e → ℂ) (τ x⁻¹) = ∑ i, A i (F i x) := by
    rw [trace_coordinates (ρ (y * x))]
    simp only [Finset.sum_mul, map_mul, Module.End.mul_apply,
      A, F, ContinuousLinearMap.comp_apply, map_smul, smul_eq_mul, ContinuousLinearMap.proj_apply]
    apply Finset.sum_congr rfl
    intro i _
    exact mul_comm _ _
  simp_rw [hsum]
  have hInt (i : Fin d) : Integrable (fun x => A i (F i x)) ν :=
    ((A i).continuous.comp (hF i)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  rw [integral_finsetSum _ (fun i _ => hInt i)]
  refine Finset.sum_congr rfl fun i _ => ?_
  exact (A i).integral_comp_comm
    ((hF i).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))

omit [CompactSpace K] [IsProbabilityMeasure ν] in
private theorem convolution_eq_trace_product (y : K) :
    Hecke.convolutionIntegral ν (compactCharacterKernel ρ) (compactCharacterKernel τ) y =
      (d : ℂ) * (e : ℂ) * star
        (∫ x, LinearMap.trace ℂ (Fin d → ℂ) (ρ (y * x)) *
          LinearMap.trace ℂ (Fin e → ℂ) (τ x⁻¹) ∂ν) := by
  unfold Hecke.convolutionIntegral
  rw [← integral_mul_left_eq_self (μ := ν) (fun x =>
    compactCharacterKernel ρ x * compactCharacterKernel τ (x⁻¹ * y)) y]
  have hk (x : K) : (y * x)⁻¹ * y = x⁻¹ := by
    rw [mul_inv_rev, mul_assoc, inv_mul_cancel, mul_one]
  simp_rw [hk]
  change _ = (d : ℂ) * (e : ℂ) * conj (∫ x, _ ∂ν)
  rw [← integral_conj, ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with x
  simp only [compactCharacterKernel, map_mul (starRingEnd ℂ), starRingEnd_apply]
  ring

/-- The idempotence and orthogonality identities for compact character projectors. -/
theorem compactCharacterProjectorConvolution : CompactCharacterProjectorConvolution K := by
  intro ν _ _
  constructor
  · intro d ρ hρ hr
    funext y
    rw [convolution_eq_trace_product ρ ρ ν y]
    have hdim :
        (d : ℂ) * (∫ x, LinearMap.trace ℂ (Fin d → ℂ) (ρ (y * x)) *
          LinearMap.trace ℂ (Fin d → ℂ) (ρ x⁻¹) ∂ν) =
          LinearMap.trace ℂ (Fin d → ℂ) (ρ y) := by
      rw [integral_trace_product ρ ρ hρ hρ ν, trace_coordinates (ρ y), Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      have h := congrArg (fun v => ρ y v i) (weightedAction_self ρ hρ ν hr (Pi.single i 1))
      simpa only [map_smul, Pi.smul_apply, smul_eq_mul] using h
    have hh := congrArg (fun z : ℂ => conj z) hdim
    simp only [map_mul (starRingEnd ℂ), map_natCast] at hh
    rw [mul_assoc]
    exact congrArg ((d : ℂ) * ·) hh
  · intro d e ρ τ hρ hτ hr ht hne
    funext y
    rw [convolution_eq_trace_product ρ τ ν y, integral_trace_product ρ τ hρ hτ ν]
    simp [weightedAction_inequivalent ρ τ hρ hτ ν hr ht hne]

end Langlands.BaseChange.Unitary
