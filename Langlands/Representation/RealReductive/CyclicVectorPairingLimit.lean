import Langlands.Representation.RealReductive.CyclicVectorFlowLimit
import Langlands.Representation.RealReductive.InductionCompactPairing
import Langlands.Representation.RealReductive.InductionContinuousVectors
import Langlands.Representation.RealReductive.InductionStatementProof

/-!
# The pairing of a translate by `exp(m H_μ)` with a continuous vector, as `m → ∞`

For continuous covariant `ψ, χ` on `K` with vectors `x, w` of the normalized induced
representation at `ν`, and `b_m = exp(m H_μ)`, the pairing `⟪π_ν(b_m) x, w⟫` is a nonzero
multiple of `∫_K ⟪ψ(k), X(b_m k b_m⁻¹)⟫ dk`, where `X` is the extension of `χ` at `-ν̄`. By
dominated convergence, these integrals converge to `∫_K ⟪ψ(k), Λ(k)⟫ dk`, where `Λ` is the
opposite-cell limit function of `χ(1)`. That function defines a vector of the induced
representation, nonzero when `χ(1) ≠ 0`.
-/

set_option autoImplicit false

noncomputable section

open MeasureTheory Topology Filter
open scoped InnerProductSpace

namespace Langlands.RealReductive

universe u v w

attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local instance] RealReductiveGroup.maximalCompactMeasurableSpace
  RealReductiveGroup.maximalCompactBorelSpace

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
  [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

namespace ParabolicPair

variable {R : RealReductiveGroup 𝔸 G} {P : ParabolicPair R}
  {σ : HilbertRepresentation.{v, w} P.zeroLeviSubgroup}

/-- On `exp X ∈ A` the inducing representation is the scalar `e^{(λ + ρ)(X)}`. -/
theorem inducingRep_splitPartExp (lam : P.ComplexDual) (X : P.splitPart) :
    P.inducingRep σ lam
        ⟨P.splitPartExp X, P.leviSubgroup_le_inducingSubgroup (P.splitPartExp X).2⟩ =
      Complex.exp (lam X + (P.rho X : ℂ)) • ContinuousLinearMap.id ℂ σ.Space := by
  have hz : P.zeroLeviPart (P.splitPartExp X) = 1 := by
    apply Subtype.ext
    rw [coe_zeroLeviPart, P.splitCoord_splitPartExp, mul_inv_cancel]
    rfl
  rw [inducingRep_apply, P.inducingLevi_of_mem_leviSubgroup (P.splitPartExp X).2]
  change Complex.exp (lam (P.splitCoord (P.splitPartExp X)) +
      (P.rho (P.splitCoord (P.splitPartExp X)) : ℂ)) • σ.action (P.zeroLeviPart (P.splitPartExp X)) =
    _
  rw [P.splitCoord_splitPartExp, hz, map_one]
  rfl

/-- The extension at `exp(tH) k` is a nonzero multiple of the extension along the flow. -/
theorem compactExtension_splitPartExp_mul (lam : P.ComplexDual)
    {χ : R.maximalCompact → σ.Space} (hχ : P.IsCompactCovariant σ χ) (H : P.splitPart) (t : ℝ)
    (g : G) :
    P.compactExtension σ lam χ ((P.splitPartExp (t • H) : G) * g) =
      Complex.exp (lam (-(t • H)) + (P.rho (-(t • H)) : ℂ)) •
        P.compactExtension σ lam χ (P.splitFlow H g t) := by
  set bS : P.inducingSubgroup :=
    ⟨P.splitPartExp (t • H), P.leviSubgroup_le_inducingSubgroup (P.splitPartExp (t • H)).2⟩
  have e : (P.splitPartExp (t • H) : G) * g = P.splitFlow H g t * (bS : G) := by
    simp only [splitFlow, bS]
    group
  have hb : bS⁻¹ = ⟨P.splitPartExp (-(t • H)),
      P.leviSubgroup_le_inducingSubgroup (P.splitPartExp (-(t • H))).2⟩ := by
    apply Subtype.ext
    simp only [bS, P.splitPartExp_neg, InvMemClass.coe_inv]
  rw [e, compactExtension_mul hχ, hb, inducingRep_splitPartExp]
  rfl

theorem continuous_splitFlow (H : P.splitPart) (t : ℝ) :
    Continuous fun g : G => P.splitFlow H g t :=
  (continuous_const.mul continuous_id).mul continuous_const

/-- **The pairing with a translate by `exp(tH)`**: for continuous covariant `ψ, χ`,
`⟪π_ν(exp tH) x_ψ, x_χ⟫ = e^{(λ+ρ)(-tH)} ∫_K ⟪ψ(k), X(b k b⁻¹)⟫ dk` with `λ = -ν̄` and `X`
the extension of `χ` at `λ`. -/
theorem inner_normalizedInductionRep_splitPartExp (hR : R.IsInnerType) (hσ : σ.IsUnitary)
    (ν : P.ComplexDual) {ψ χ : C(R.maximalCompact, σ.Space)} (hψ : P.IsCompactCovariant σ ψ)
    (hχ : P.IsCompactCovariant σ χ) (H : P.splitPart) (t : ℝ) :
    ⟪P.normalizedInductionRep σ ν (P.splitPartExp (t • H) : G) (P.compactPictureVector ν hψ),
        P.compactPictureVector ν hχ⟫_ℂ =
      Complex.exp (P.hermitianDualExponent ν (-(t • H)) + (P.rho (-(t • H)) : ℂ)) *
        ∫ k : R.maximalCompact,
          ⟪ψ k, P.compactExtension σ (P.hermitianDualExponent ν) χ (P.splitFlow H k t)⟫_ℂ
            ∂R.maximalCompactHaar := by
  rw [normalizedInductionRep_compactPictureVector, Submodule.coe_inner,
    coe_compactPictureVector, coe_compactPictureVector, L2.inner_def]
  have h1 := ContinuousMap.coeFn_toLp (p := 2) (μ := R.maximalCompactHaar) (𝕜 := ℂ)
    (P.compactTranslate ν (P.splitPartExp (t • H) : G) hψ)
  have h2 := ContinuousMap.coeFn_toLp (p := 2) (μ := R.maximalCompactHaar) (𝕜 := ℂ) χ
  have h3 : (fun a => ⟪(ContinuousMap.toLp 2 R.maximalCompactHaar ℂ
        (P.compactTranslate ν (P.splitPartExp (t • H) : G) hψ) : R.maximalCompact → σ.Space) a,
        (ContinuousMap.toLp 2 R.maximalCompactHaar ℂ χ : R.maximalCompact → σ.Space) a⟫_ℂ)
      =ᵐ[R.maximalCompactHaar]
        fun a => ⟪P.compactTranslate ν (P.splitPartExp (t • H) : G) hψ a, χ a⟫_ℂ := by
    filter_upwards [h1, h2] with a ha1 ha2
    rw [ha1, ha2]
  rw [integral_congr_ae h3]
  simp only [compactTranslate_apply]
  rw [P.integral_inner_compactExtension_hermitianDual (σ := σ) hR hσ ν hψ ψ.continuous hχ
      χ.continuous,
    ← integral_const_mul]
  congr 1
  funext k
  rw [compactExtension_splitPartExp_mul _ hχ, inner_smul_right]

/-- **Dominated convergence**: `∫_K ⟪ψ(k), X(b_m k b_m⁻¹)⟫ dk → ∫_K ⟪ψ(k), Λ(k)⟫ dk`, where `Λ`
is the opposite-cell limit function of `χ(1)`. -/
theorem tendsto_integral_inner_compactExtension_splitFlow (hR : R.IsInnerType)
    (hP : P.IsMinimal) (hσ : σ.IsUnitary) {lam : P.ComplexDual} {μ : Module.Dual ℝ P.splitPart}
    (hlam : ∀ X, μ X = -(lam X).re - P.rho X) {Hμ : P.splitPart} (hμ : P.IsTraceDual μ Hμ)
    (hH : ∀ α ∈ P.positiveRoots, 0 < α Hμ) (ψ : C(R.maximalCompact, σ.Space))
    {χ : C(R.maximalCompact, σ.Space)} (hχ : P.IsCompactCovariant σ χ) :
    Tendsto (fun m : ℕ => ∫ k : R.maximalCompact,
        ⟪ψ k, P.compactExtension σ lam χ (P.splitFlow Hμ k m)⟫_ℂ ∂R.maximalCompactHaar) atTop
      (𝓝 (∫ k : R.maximalCompact, ⟪ψ k, P.oppositeLimit σ lam (χ 1) k⟫_ℂ
        ∂R.maximalCompactHaar)) := by
  have hC : ∀ k, ‖χ k‖ ≤ ‖χ‖ := fun k => χ.norm_coe_le_norm k
  refine tendsto_integral_of_dominated_convergence (fun _ => ‖ψ‖ * ‖χ‖) (fun m => ?_)
    (integrable_const _) (fun m => Eventually.of_forall fun k => ?_)
    (Eventually.of_forall fun k => ?_)
  · exact (ψ.continuous.inner ((continuous_compactExtension hχ χ.continuous).comp
      ((P.continuous_splitFlow Hμ m).comp continuous_subtype_val))).aestronglyMeasurable
  · exact (norm_inner_le_norm _ _).trans (mul_le_mul (ψ.norm_coe_le_norm k)
      (P.norm_compactExtension_splitFlow_le hP hσ hlam hμ hC k (Nat.cast_nonneg m))
      (norm_nonneg _) (norm_nonneg _))
  · exact tendsto_const_nhds.inner
      (P.tendsto_compactExtension_splitFlow hR hP hσ hlam hμ hH hχ χ.continuous hC k)

/-- The opposite-cell limit function of `χ(1)` is strongly measurable on `K`: it is a pointwise
limit of continuous functions. -/
theorem stronglyMeasurable_oppositeLimit (hR : R.IsInnerType) (hP : P.IsMinimal)
    (hσ : σ.IsUnitary) {lam : P.ComplexDual} {μ : Module.Dual ℝ P.splitPart}
    (hlam : ∀ X, μ X = -(lam X).re - P.rho X) {Hμ : P.splitPart} (hμ : P.IsTraceDual μ Hμ)
    (hH : ∀ α ∈ P.positiveRoots, 0 < α Hμ)
    {χ : R.maximalCompact → σ.Space} (hχ : P.IsCompactCovariant σ χ) (hχc : Continuous χ)
    {C : ℝ} (hC : ∀ k, ‖χ k‖ ≤ C) :
    StronglyMeasurable (fun k : R.maximalCompact => P.oppositeLimit σ lam (χ 1) k) := by
  have _ := R.secondCountableTopology
  exact stronglyMeasurable_of_tendsto atTop
    (f := fun (m : ℕ) (k : R.maximalCompact) =>
      P.compactExtension σ lam χ (P.splitFlow Hμ k m))
    (fun m => ((continuous_compactExtension hχ hχc).comp
      ((P.continuous_splitFlow Hμ m).comp continuous_subtype_val)).stronglyMeasurable)
    (tendsto_pi_nhds.mpr fun k =>
      P.tendsto_compactExtension_splitFlow hR hP hσ hlam hμ hH hχ hχc hC k)

/-- **The opposite-cell limit vector**: the opposite-cell limit function of `χ(1)` is the
almost-everywhere representative of a vector of the induced representation (at any exponent
`ν`; the Hilbert space does not depend on `ν`). -/
theorem exists_vector_ae_eq_oppositeLimit (hR : R.IsInnerType) (hP : P.IsMinimal)
    (hσ : σ.IsUnitary) {lam : P.ComplexDual} {μ : Module.Dual ℝ P.splitPart}
    (hlam : ∀ X, μ X = -(lam X).re - P.rho X) {Hμ : P.splitPart} (hμ : P.IsTraceDual μ Hμ)
    (hH : ∀ α ∈ P.positiveRoots, 0 < α Hμ) (ν : P.ComplexDual)
    {χ : C(R.maximalCompact, σ.Space)} (hχ : P.IsCompactCovariant σ χ) :
    ∃ Λ : P.normalizedInductionSpace σ ν,
      ((Λ : Lp σ.Space 2 R.maximalCompactHaar) : R.maximalCompact → σ.Space)
        =ᵐ[R.maximalCompactHaar] fun k => P.oppositeLimit σ lam (χ 1) k := by
  have hC : ∀ k, ‖χ k‖ ≤ ‖χ‖ := fun k => χ.norm_coe_le_norm k
  have hm := P.stronglyMeasurable_oppositeLimit hR hP hσ hlam hμ hH hχ χ.continuous hC
  have hL : MemLp (fun k : R.maximalCompact => P.oppositeLimit σ lam (χ 1) k) 2
      R.maximalCompactHaar :=
    MemLp.of_bound hm.aestronglyMeasurable ‖χ‖ (Eventually.of_forall fun k =>
      P.norm_oppositeLimit_le hR hP hσ hlam hμ hH hχ χ.continuous hC k)
  refine ⟨⟨hL.toLp _, ?_⟩, hL.coeFn_toLp⟩
  rw [normalizedInductionSpace_eq_compact, mem_normalizedInductionCompact_iff]
  intro k hk
  have hF := hL.coeFn_toLp
  have hF' := (R.measurePreserving_mul_right_maximalCompactHaar k).quasiMeasurePreserving.ae_eq_comp
    hF
  refine hF'.trans (Filter.EventuallyEq.trans ?_ (hF.fun_comp (σ.action ⟨k, hk⟩⁻¹)).symm)
  refine Eventually.of_forall fun x => ?_
  simp only [Function.comp_apply]
  exact P.isCompactCovariant_oppositeLimit hR hP hσ hlam hμ hH hχ χ.continuous hC x k k.2 hk

/-- The inducing representation is invertible: `π_λ(s)⁻¹ w ≠ 0` for `w ≠ 0`. -/
theorem inducingRep_inv_apply_ne_zero (lam : P.ComplexDual) (s : P.inducingSubgroup)
    {w : σ.Space} (hw : w ≠ 0) : P.inducingRep σ lam s⁻¹ w ≠ 0 := by
  intro h
  apply hw
  have e : P.inducingRep σ lam s (P.inducingRep σ lam s⁻¹ w) = w := by
    change (P.inducingRep σ lam s * P.inducingRep σ lam s⁻¹) w = w
    rw [← map_mul, mul_inv_cancel, map_one]
    rfl
  rw [← e, h, map_zero]

/-- **The opposite-cell limit vector is nonzero** when `χ(1) ≠ 0`: the limit function does not
vanish on the open neighbourhood `K ∩ N̄ S` of `1` in `K`. -/
theorem ne_zero_of_ae_eq_oppositeLimit (hP : P.IsMinimal) (lam : P.ComplexDual) {w : σ.Space}
    (hw : w ≠ 0) {f : Lp σ.Space 2 R.maximalCompactHaar}
    (hf : (f : R.maximalCompact → σ.Space) =ᵐ[R.maximalCompactHaar]
      fun k => P.oppositeLimit σ lam w k) : f ≠ 0 := by
  intro h0
  rw [h0] at hf
  have h0' := (Lp.coeFn_zero σ.Space 2 R.maximalCompactHaar).symm.trans hf
  set U : Set R.maximalCompact := {k | (k : G) ∈ P.oppositeCell}
  have hU : IsOpen U := (P.isOpen_oppositeCell hP).preimage continuous_subtype_val
  have hU1 : (1 : R.maximalCompact) ∈ U := P.one_mem_oppositeCell
  have hpos : 0 < R.maximalCompactHaar U := hU.measure_pos _ ⟨1, hU1⟩
  have hnull : R.maximalCompactHaar {k | (0 : R.maximalCompact → σ.Space) k ≠
      P.oppositeLimit σ lam w k} = 0 := h0'
  refine hpos.ne' (measure_mono_null (fun k hk => ?_) hnull)
  change (0 : σ.Space) ≠ P.oppositeLimit σ lam w k
  have hk : (k : G) ∈ P.oppositeCell := hk
  simp only [oppositeLimit, hk, ↓reduceDIte]
  exact (inducingRep_inv_apply_ne_zero lam _ hw).symm

end ParabolicPair

end Langlands.RealReductive
