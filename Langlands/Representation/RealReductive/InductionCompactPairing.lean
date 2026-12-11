import Langlands.Representation.RealReductive.ParabolicModularCharacter
import Langlands.Representation.RealReductive.ZeroGroupHaar
import Langlands.Representation.RealReductive.Induction
import Langlands.Analysis.Local.CompactFactorizationRightModular
import Langlands.Representation.RealReductive.LanglandsClassification.NormalizedInductionHermitianPairing

/-!
# The compact pairing of the induced pictures at `ν` and `-ν̄`

For a parabolic pair `P` of a linear real reductive group of inner type, a unitary
representation `σ` of `M` and continuous covariant functions `ψ, χ : K → E`, the integral over
`K` of `⟪F(g⁻¹ k), χ(k)⟫`, where `F` is the extension of `ψ` at the exponent `ν`, equals the
integral of `⟪ψ(k), X(g k)⟫`, where `X` is the extension of `χ` at `-ν̄`.
-/

set_option autoImplicit false

noncomputable section

open MeasureTheory MeasureTheory.Measure Topology
open scoped InnerProductSpace ComplexConjugate NNReal ENNReal

namespace Langlands.RealReductive

universe u v w

attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local instance 50] moduleNormedRing moduleNormedAlgebra moduleNormedRing_completeSpace
attribute [local instance] RealReductiveGroup.maximalCompactMeasurableSpace
  RealReductiveGroup.maximalCompactBorelSpace

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
  [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

namespace RealReductiveGroup

variable (R : RealReductiveGroup 𝔸 G)

/-- The normalized Haar measure of the compact group `K` is invariant under inversion. -/
instance instIsInvInvariantMaximalCompactHaar : R.maximalCompactHaar.IsInvInvariant := by
  constructor
  have : IsProbabilityMeasure R.maximalCompactHaar.inv := by
    constructor
    rw [Measure.inv_apply, Set.inv_univ, measure_univ]
  have : R.maximalCompactHaar.inv.IsHaarMeasure := { }
  exact isHaarMeasure_eq_of_isProbabilityMeasure _ _

end RealReductiveGroup

namespace ParabolicPair

variable {R : RealReductiveGroup 𝔸 G} (P : ParabolicPair R)

/-- **Right translation over `K` of a function transforming by the modular character of
`M A N`.** If `φ` is continuous with `φ(s y) = e^{2ρ(H_s)} φ(y)` for `s ∈ M A N`, then
`∫_K φ(k g) dk = ∫_K φ(k) dk`. -/
theorem integral_compact_mul_right_of_inducing (hR : R.IsInnerType) {φ : G → ℝ}
    (hφ : Continuous φ)
    (hcov : ∀ (s : P.inducingSubgroup) (y : G),
      φ (s * y) = Real.exp (2 * P.rho (P.splitCoord (P.inducingLevi s))) * φ y)
    (g : G) :
    ∫ k : R.maximalCompact, φ (k * g) ∂R.maximalCompactHaar =
      ∫ k : R.maximalCompact, φ k ∂R.maximalCompactHaar := by
  let := R.t2Space
  let := R.locallyCompactSpace
  let := R.secondCountableTopology
  let : MeasurableSpace G := borel G
  let : BorelSpace G := ⟨rfl⟩
  let : MeasurableSpace P.inducingSubgroup := borel _
  let : BorelSpace P.inducingSubgroup := ⟨rfl⟩
  let : SecondCountableTopology P.inducingSubgroup :=
    TopologicalSpace.Subtype.secondCountableTopology (P.inducingSubgroup : Set G)
  let μ : Measure G := haar
  let : μ.IsMulRightInvariant := ⟨fun x => by
    rw [map_right_mul_eq_modularCharacterFun_smul μ x]
    have h : modularCharacterFun x = 1 := R.modularCharacter_eq_one hR x
    rw [h, one_smul]⟩
  have hι : IsClosedEmbedding (P.inducingSubgroup.subtype : P.inducingSubgroup →* G) :=
    P.isClosed_inducingSubgroup.isClosedEmbedding_subtypeVal
  have hPK : ∀ g : G, ∃ q : P.inducingSubgroup, ∃ k ∈ R.maximalCompact,
      P.inducingSubgroup.subtype q * k = g := by
    intro g
    obtain ⟨k, s, h⟩ := P.exists_compact_mul_inducing g⁻¹
    refine ⟨s⁻¹, (k : G)⁻¹, R.maximalCompact.inv_mem k.2, ?_⟩
    simp only [Subgroup.coe_subtype, Subgroup.coe_inv]
    rw [← mul_inv_rev, h, inv_inv]
  have key : ∀ ψ : G → ℝ, Continuous ψ →
      (∀ (s : P.inducingSubgroup) (y : G),
        ψ (s * y) = Real.exp (2 * P.rho (P.splitCoord (P.inducingLevi s))) * ψ y) →
      (∫⁻ k : R.maximalCompact, ENNReal.ofReal (ψ (k * g)) ∂R.maximalCompactHaar) =
        ∫⁻ k : R.maximalCompact, ENNReal.ofReal (ψ k) ∂R.maximalCompactHaar := by
    intro ψ hψ hcovψ
    have hequiv : ∀ (q : P.inducingSubgroup) (y : G),
        ENNReal.ofReal (ψ (P.inducingSubgroup.subtype q * y)) =
          (Measure.modularCharacter q : ℝ≥0∞) * ENNReal.ofReal (ψ y) := by
      intro q y
      simp only [Subgroup.coe_subtype]
      rw [hcovψ, ENNReal.ofReal_mul (Real.exp_pos _).le, ← P.modularCharacter_inducingSubgroup q,
        ENNReal.ofReal_coe_nnreal]
    let inherited : MeasurableSpace R.maximalCompact := Subtype.instMeasurableSpace
    have hInherited : @BorelSpace R.maximalCompact _ inherited := Subtype.borelSpace _
    have ht (s : MeasurableSpace R.maximalCompact) (hs : @BorelSpace R.maximalCompact _ s) :
        letI := s
        ∀ ν : Measure R.maximalCompact, ν.IsHaarMeasure →
          (∫⁻ k : R.maximalCompact, ENNReal.ofReal (ψ ((k : G) * g)) ∂ν) =
            ∫⁻ k : R.maximalCompact, ENNReal.ofReal (ψ (k : G)) ∂ν := by
      have heq : s = inherited := hs.measurable_eq.trans hInherited.measurable_eq.symm
      subst s
      intro ν hν
      exact CompactFactorization.lintegral_compact_mul_right_of_modular_hom
        P.inducingSubgroup.subtype hι R.maximalCompact R.isMaximalCompact.1 hPK μ ν
        (fun y => ENNReal.ofReal (ψ y)) hψ.measurable.ennreal_ofReal hequiv g
    exact ht _ (RealReductiveGroup.maximalCompactBorelSpace R) R.maximalCompactHaar inferInstance
  have hint : ∀ x : G, Integrable (fun k : R.maximalCompact => φ (k * x)) R.maximalCompactHaar :=
    fun x => (hφ.comp (continuous_subtype_val.mul continuous_const)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have h1 := hint 1
  simp only [mul_one] at h1
  rw [integral_eq_lintegral_pos_part_sub_lintegral_neg_part (hint g),
    integral_eq_lintegral_pos_part_sub_lintegral_neg_part h1,
    key φ hφ hcov, key (fun y => -φ y) hφ.neg (fun s y => by rw [hcov]; ring)]

/-- **Left translation over `K` of a complex function transforming on the right by the inverse
modular character.** If `f` is continuous with `f(y s) = e^{2ρ(H_{s⁻¹})} f(y)` for
`s ∈ M A N`, then `∫_K f(g k) dk = ∫_K f(k) dk`. -/
theorem integral_compact_mul_left_of_inducing (hR : R.IsInnerType) {f : G → ℂ}
    (hf : Continuous f)
    (hcov : ∀ (s : P.inducingSubgroup) (y : G),
      f (y * s) = (Real.exp (2 * P.rho (P.splitCoord (P.inducingLevi s⁻¹))) : ℂ) * f y)
    (g : G) :
    ∫ k : R.maximalCompact, f (g * k) ∂R.maximalCompactHaar =
      ∫ k : R.maximalCompact, f k ∂R.maximalCompactHaar := by
  have hpart : ∀ φ : ℂ → ℝ, (∀ (r : ℝ) (z : ℂ), φ (r * z) = r * φ z) → Continuous φ →
      ∫ k : R.maximalCompact, φ (f (g * k)) ∂R.maximalCompactHaar =
        ∫ k : R.maximalCompact, φ (f k) ∂R.maximalCompactHaar := by
    intro φ hφ hφc
    have h := P.integral_compact_mul_right_of_inducing hR (φ := fun y => φ (f y⁻¹))
      (hφc.comp (hf.comp continuous_inv)) (fun s y => by
        have hs := hcov s⁻¹ y⁻¹
        rw [inv_inv, Subgroup.coe_inv] at hs
        simp only [mul_inv_rev]
        rw [hs, hφ]) g⁻¹
    simp only [mul_inv_rev, inv_inv] at h
    have h1 := integral_inv_eq_self (fun k : R.maximalCompact => φ (f (g * k)))
      R.maximalCompactHaar
    have h2 := integral_inv_eq_self (fun k : R.maximalCompact => φ (f k)) R.maximalCompactHaar
    simp only [Subgroup.coe_inv] at h1 h2
    rw [← h1, ← h2]
    exact h
  have hint : ∀ x : G, Integrable (fun k : R.maximalCompact => f (x * k)) R.maximalCompactHaar :=
    fun x => (hf.comp (continuous_const.mul continuous_subtype_val)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have h1 := hint 1
  simp only [one_mul] at h1
  have hre := hpart Complex.re (fun r z => Complex.re_ofReal_mul r z) Complex.continuous_re
  have him := hpart Complex.im (fun r z => Complex.im_ofReal_mul r z) Complex.continuous_im
  rw [← integral_re_add_im (hint g), ← integral_re_add_im h1]
  exact congrArg₂ (fun a b : ℝ => (a : ℂ) + b * RCLike.I) hre him

variable (σ : HilbertRepresentation.{v, w} P.zeroLeviSubgroup)

/-- The inducing representations at `ν` and `-ν̄` of a unitary `σ` are adjoint up to the
modular character: `⟪(σ ⊗ e^{ν+ρ})(s) x, (σ ⊗ e^{-ν̄+ρ})(s) y⟫ = e^{2ρ(H_s)} ⟪x, y⟫`. -/
theorem inner_inducingRep_hermitianDual (hσ : σ.IsUnitary) (ν : P.ComplexDual)
    (s : P.inducingSubgroup) (x y : σ.Space) :
    ⟪P.inducingRep σ ν s x, P.inducingRep σ (P.hermitianDualExponent ν) s y⟫_ℂ =
      (Real.exp (2 * P.rho (P.splitCoord (P.inducingLevi s))) : ℂ) * ⟪x, y⟫_ℂ := by
  simp only [P.inducingRep_apply, _root_.smul_apply, inner_smul_left,
    inner_smul_right, ← Complex.exp_conj, map_add, Complex.conj_ofReal,
    P.hermitianDualExponent_apply, hσ _ x y]
  rw [← mul_assoc, ← Complex.exp_add, Complex.ofReal_exp]
  congr 2
  push_cast
  ring

/-- **The compact pairing of the pictures at `ν` and `-ν̄`.** For a unitary `σ` and
continuous covariant `ψ, χ : K → E`, with extensions `F_ν^ψ` and `F_{-ν̄}^χ` to `G`,
`∫_K ⟪F_ν^ψ(g⁻¹ k), χ(k)⟫ dk = ∫_K ⟪ψ(k), F_{-ν̄}^χ(g k)⟫ dk`. -/
theorem integral_inner_compactExtension_hermitianDual (hR : R.IsInnerType) (hσ : σ.IsUnitary)
    (ν : P.ComplexDual) {ψ χ : R.maximalCompact → σ.Space} (hψ : P.IsCompactCovariant σ ψ)
    (hψc : Continuous ψ) (hχ : P.IsCompactCovariant σ χ) (hχc : Continuous χ) (g : G) :
    ∫ k : R.maximalCompact, ⟪P.compactExtension σ ν ψ (g⁻¹ * k), χ k⟫_ℂ
        ∂R.maximalCompactHaar =
      ∫ k : R.maximalCompact,
        ⟪ψ k, P.compactExtension σ (P.hermitianDualExponent ν) χ (g * k)⟫_ℂ
          ∂R.maximalCompactHaar := by
  set F := P.compactExtension σ ν ψ
  set X := P.compactExtension σ (P.hermitianDualExponent ν) χ
  have hF : Continuous F := continuous_compactExtension hψ hψc
  have hX : Continuous X := continuous_compactExtension hχ hχc
  have h := P.integral_compact_mul_left_of_inducing hR (f := fun y => ⟪F (g⁻¹ * y), X y⟫_ℂ)
    ((hF.comp (continuous_const.mul continuous_id)).inner hX) (fun s y => by
      simp only [F, X]
      rw [← mul_assoc, compactExtension_mul hψ, compactExtension_mul hχ,
        P.inner_inducingRep_hermitianDual σ hσ]) g
  simp only [← mul_assoc, inv_mul_cancel, one_mul] at h
  simp only [compactExtension_apply_compact hψ, compactExtension_apply_compact hχ, F, X] at h
  exact h.symm

end ParabolicPair

end Langlands.RealReductive
