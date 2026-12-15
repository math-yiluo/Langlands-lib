import Langlands.Representation.RealReductive.UniformInducedTraceBound
import Langlands.Representation.RealReductive.InductionCompactPicture
import Langlands.Representation.RealReductive.InductionMultiplication
import Langlands.Representation.RealReductive.IwasawaHeight
import Langlands.Representation.RealReductive.InductionFrobenius
import Langlands.Representation.RealReductive.IrreducibleUnitaryMultiplicityProof
import Langlands.Representation.RealReductive.InductionUnitarity

/-! # Dependence on the exponent in the compact picture -/

noncomputable section

set_option autoImplicit false

open Langlands.LinearLieGroup MeasureTheory Set Langlands.Archimedean
open Langlands.Analysis Langlands.Analysis.OperatorIdeals
open scoped InnerProductSpace CompactlySupported

namespace Langlands.RealReductive.InducedTrace

open ParabolicPair

attribute [local instance] RealReductiveGroup.maximalCompactMeasurableSpace
  RealReductiveGroup.maximalCompactBorelSpace

universe u v w

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
  [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {R : RealReductiveGroup 𝔸 G} (P : ParabolicPair R)
  (σ : HilbertRepresentation.{v, w} P.zeroLeviSubgroup)

local notation "H" => P.normalizedInductionSpace σ 0
local notation "V" => Lp σ.Space 2 R.maximalCompactHaar
local notation "K" => R.maximalCompact

/-- The identification acts by the identity on the ambient `L²` space. -/
def identify (ν : P.ComplexDual) : H ≃ₗᵢ[ℂ] P.normalizedInductionSpace σ ν :=
  LinearIsometryEquiv.ofEq _ _ (P.normalizedInductionSpace_eq σ 0 ν)

/-- The actions at all parameters on the space at zero. -/
def action (ν : P.ComplexDual) : G →* (H →L[ℂ] H) :=
  (identify P σ ν).symm.toContinuousLinearEquiv.conjContinuousAlgEquiv.toAlgEquiv.toMonoidHom.comp
    (P.normalizedInductionRep σ ν)

omit [IsTopologicalGroup G] in
private theorem conjugate_continuous {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] (e : E ≃ₗᵢ[ℂ] F) (π : G →* (F →L[ℂ] F))
    (hc : IsContinuousRepresentation π) : IsContinuousRepresentation
      (e.symm.toContinuousLinearEquiv.conjContinuousAlgEquiv.toAlgEquiv.toMonoidHom.comp π) := by
  change Continuous (fun p : G × E => e.symm (π p.1 (e p.2)))
  exact e.symm.continuous.comp (hc.comp (continuous_fst.prodMk (e.continuous.comp continuous_snd)))

theorem continuous_action (ν : P.ComplexDual) : IsContinuousRepresentation (action P σ ν) :=
  conjugate_continuous (identify P σ ν) _ (P.isContinuousRepresentation_normalizedInductionRep σ ν)

private theorem continuous_eval (ν : P.ComplexDual) : Continuous (fun x => ν x) := by
  let := moduleNormedRing 𝔸
  let := moduleNormedAlgebra 𝔸
  exact (ν : P.splitPart →ₗ[ℝ] ℂ).continuous_of_finiteDimensional

variable {X : Type*} [TopologicalSpace X] [CompactSpace X]

private def multiplier (a : X → G) (ha : Continuous a) (ν : P.ComplexDual) : C(X, ℂ) :=
  ⟨fun x => Complex.exp (-ν (P.iwasawaHeight (a x))),
    Complex.continuous_exp.comp (((continuous_eval P ν).comp (P.continuous_iwasawaHeight.comp ha)).neg)⟩

private theorem differentiable_multiplier (a : X → G) (ha : Continuous a) :
    Differentiable ℂ (multiplier P a ha) := by
  let : FiniteDimensional ℂ P.ComplexDual := (ComplexDual.coordinates P).symm.finiteDimensional
  let L : P.ComplexDual →ₗ[ℂ] C(X, ℂ) :=
    { toFun := fun ν => ⟨fun x => -ν (P.iwasawaHeight (a x)),
        ((continuous_eval P ν).comp (P.continuous_iwasawaHeight.comp ha)).neg⟩
      map_add' := by
        intro ν η
        ext x
        change -(ν _ + η _) = -ν _ + -η _
        rw [neg_add]
      map_smul' := by
        intro c ν
        ext x
        change -(c • ν _) = c • -ν _
        rw [smul_neg] }
  have he : multiplier P a ha = NormedSpace.exp ∘ L.toContinuousLinearMap := by
    ext ν x
    rw [Function.comp_apply, show multiplier P a ha ν x = Complex.exp (L ν x) from rfl,
      Complex.exp_eq_exp_ℂ]
    exact (NormedSpace.map_exp (ContinuousMap.evalAlgHom ℂ ℂ x)
      (continuous_eval_const x) (L ν)).symm
  rw [he]
  exact Differentiable.comp (fun z => (NormedSpace.exp_analytic (𝕂 := ℂ) z).differentiableAt)
    L.toContinuousLinearMap.differentiable

private def weight (g : G) (ν : P.ComplexDual) : C(K, ℂ) :=
  multiplier P (fun k : K => g⁻¹ * k) (continuous_const.mul continuous_subtype_val) ν

private theorem action_formula_aux (ν η : P.ComplexDual) (he : ν + -ν = η) (g : G)
    (x : P.normalizedInductionSpace σ η) (y : P.normalizedInductionSpace σ ν)
    (hxy : (x : V) = (y : V)) :
    (P.normalizedInductionRep σ ν g y : V) =
      compactMul σ (weight P g ν) (P.normalizedInductionRep σ η g x) := by
  subst η
  let f (z : G) := Complex.exp (-ν (P.iwasawaHeight z))
  have hf : P.IsRightCovariant (-ν) f := by
    intro z s
    unfold f
    rw [P.iwasawaHeight_mul_inducing, map_add, neg_add, add_comm, Complex.exp_add]
    rfl
  have hc : Continuous f :=
    Complex.continuous_exp.comp ((continuous_eval P ν).comp P.continuous_iwasawaHeight).neg
  let h₁ : P.compactInvariant := ⟨1, fun _ _ _ => rfl⟩
  let h₂ : P.compactInvariant := ⟨weight P g ν, compactRestrict_mem_compactInvariant
    (hc.comp (continuous_const.mul continuous_id)) (hf.translate g)⟩
  have h₁f (k : K) : (h₁ : C(K, ℂ)) k = f k := by
    change 1 = Complex.exp (-ν (P.iwasawaHeight k))
    rw [P.iwasawaHeight_compact, map_zero, neg_zero, Complex.exp_zero]
  have hx : inductionMul σ ν (ν + -ν) h₁ x = y := by
    apply Subtype.ext
    exact (compactMul_one (σ := σ) x).trans hxy
  have h := normalizedInductionRep_inductionMul ν (-ν) hf g h₁ h₂ h₁f (fun _ => rfl) x
  rw [hx] at h
  exact congrArg Subtype.val h

private theorem action_formula (ν : P.ComplexDual) (g : G) (x : H) :
    (action P σ ν g x : V) = compactMul σ (weight P g ν) (P.normalizedInductionRep σ 0 g x) :=
  action_formula_aux P σ ν 0 (add_neg_cancel ν) g x (identify P σ ν x) rfl

private theorem differentiable_coefficient (g : G) (x : H) :
    Differentiable ℂ (fun ν => ⟪x, action P σ ν g x⟫_ℂ) := by
  let y : V := P.normalizedInductionRep σ 0 g x
  let L := (innerSL ℂ (x : V)).comp ((compactMul σ).flip y)
  have he : (fun ν => ⟪x, action P σ ν g x⟫_ℂ) = L ∘ weight P g := by
    funext ν
    change ⟪(x : V), (action P σ ν g x : V)⟫_ℂ = _
    rw [action_formula]
    rfl
  rw [he]
  exact L.differentiable.comp (differentiable_multiplier P _ (continuous_const.mul continuous_subtype_val))

private theorem weight_bound (S : Set P.ComplexDual) (hS : IsCompact S)
    (D : Set G) (hD : IsCompact D) : ∃ B : ℝ, ∀ ν ∈ S, ∀ g ∈ D, ‖weight P g ν‖ ≤ B := by
  let : CompactSpace D := isCompact_iff_compactSpace.mp hD
  let a (p : D × K) := (p.1.val)⁻¹ * p.2.val
  have ha : Continuous a := (continuous_subtype_val.comp continuous_fst).inv.mul
    (continuous_subtype_val.comp continuous_snd)
  obtain ⟨B, hB⟩ := hS.exists_bound_of_continuousOn
    (differentiable_multiplier P a ha).continuous.continuousOn
  refine ⟨|B|, fun ν hν g hg => (ContinuousMap.norm_le _ (abs_nonneg _)).mpr fun k => ?_⟩
  exact ((multiplier P a ha ν).norm_coe_le_norm (⟨g, hg⟩, k)).trans
    ((hB ν hν).trans (le_abs_self _))

private theorem norm_zero_action (hR : R.IsInnerType) (hu : σ.IsUnitary) (g : G) (x : H) :
    ‖P.normalizedInductionRep σ 0 g x‖ = ‖x‖ := by
  have e := P.isUnitary_normalizedInduction σ 0 hR hu (fun _ => rfl) g x x
  change ⟪P.normalizedInductionRep σ 0 g x, P.normalizedInductionRep σ 0 g x⟫_ℂ = ⟪x, x⟫_ℂ at e
  exact (norm_eq_sqrt_re_inner (𝕜 := ℂ) (P.normalizedInductionRep σ 0 g x)).trans
    ((congrArg (fun z : ℂ => Real.sqrt z.re) e).trans
      (norm_eq_sqrt_re_inner (𝕜 := ℂ) x).symm)

private theorem action_bound (hR : R.IsInnerType) (hu : σ.IsUnitary) (S : Set P.ComplexDual)
    (hS : IsCompact S) (D : Set G) (hD : IsCompact D) :
    ∃ B : ℝ, ∀ ν ∈ S, ∀ g ∈ D, ‖action P σ ν g‖ ≤ B := by
  obtain ⟨B, hB⟩ := weight_bound P S hS D hD
  refine ⟨‖compactMul σ‖ * |B|, fun ν hν g hg =>
    ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun x => ?_⟩
  change ‖(action P σ ν g x : V)‖ ≤ _
  rw [action_formula]
  refine ((compactMul σ (weight P g ν)).le_opNorm _).trans ?_
  have h := (compactMul σ).le_opNorm (weight P g ν)
  change ‖compactMul σ (weight P g ν)‖ * ‖P.normalizedInductionRep σ 0 g x‖ ≤ _
  rw [norm_zero_action P σ hR hu]
  exact mul_le_mul_of_nonneg_right (h.trans (mul_le_mul_of_nonneg_left
    ((hB ν hν g hg).trans (le_abs_self _)) (norm_nonneg _))) (norm_nonneg _)

private theorem action_compact (ν : P.ComplexDual) :
    (action P σ ν).comp R.maximalCompact.subtype =
      (P.normalizedInductionRep σ 0).comp R.maximalCompact.subtype := by
  apply MonoidHom.ext
  intro k
  apply ContinuousLinearMap.ext
  intro x
  apply Subtype.ext
  have he : weight P (k : G) ν = 1 := by
    ext l
    change Complex.exp (-ν (P.iwasawaHeight ((k⁻¹ * l : K) : G))) = 1
    rw [P.iwasawaHeight_compact, map_zero, neg_zero, Complex.exp_zero]
  exact (action_formula P σ ν (k : G) x).trans (by rw [he, compactMul_one]; rfl)

private theorem compact_basis {E : Type w} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [CompleteSpace E] (π : G →* (E →L[ℂ] E)) (J : Subgroup G) [CompactSpace J]
    [MeasurableSpace J] [BorelSpace J] (hc : IsContinuousRepresentation (π.comp J.subtype))
    (hn : ∀ (k : J) (x : E), ‖π k x‖ = ‖x‖) {C : ℝ} (hm : HasCompactTypeMultiplicityBound π J C) :
    ∃ (ι : Type w) (b : HilbertBasis ι ℂ E), ∀ (w : C_c(J, ℂ)) (s : Finset ι),
      ∑ i ∈ s, ‖integratedCompactSupportAction (π.comp J.subtype) hc
        (compactProbabilityHaar J) w (b i)‖ ^ 2 ≤ max C 0 * ∫ k, ‖w k‖ ^ 2 ∂compactProbabilityHaar J := by
  obtain ⟨ι, b, hb⟩ := exists_hilbertBasis_compactIntegration_bound π J
    (ContinuousLinearEquiv.refl ℂ E) hc hn hm
  exact ⟨ι, b, hb⟩

private theorem trace_of_fixed_compact {E Z : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [CompleteSpace E] [NormedAddCommGroup Z] [NormedSpace ℂ Z] [FiniteDimensional ℂ Z]
    (π : G →* (E →L[ℂ] E)) (J : Subgroup G) [CompactSpace J] [MeasurableSpace J] [BorelSpace J]
    (hc : IsContinuousRepresentation π) (hn : ∀ (k : J) (x : E), ‖π k x‖ = ‖x‖)
    {C : ℝ} (hm : HasCompactTypeMultiplicityBound π J C)
    (ρ : Z → G →* (E →L[ℂ] E)) (hρ : ∀ z, IsContinuousRepresentation (ρ z))
    (he : ∀ z, (ρ z).comp J.subtype = π.comp J.subtype)
    (hB : ∀ S : Set Z, IsCompact S → ∀ D : Set G, IsCompact D →
      ∃ B : ℝ, ∀ z ∈ S, ∀ g ∈ D, ‖ρ z g‖ ≤ B)
    (hd : ∀ (g : G) (x : E), Differentiable ℂ (fun z => ⟪x, ρ z g x⟫_ℂ))
    [MeasurableSpace G] [BorelSpace G] (μ : Measure G) [μ.IsHaarMeasure] (f : GlobalTestFunction R) :
    (∀ z, IsTraceClass (integratedCompactSupportAction (ρ z) (hρ z) μ (globalTestWeight R f))) ∧
      Differentiable ℂ (fun z => operatorTrace
        (integratedCompactSupportAction (ρ z) (hρ z) μ (globalTestWeight R f))) := by
  have hπ : IsContinuousRepresentation (π.comp J.subtype) :=
    hc.comp ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd)
  obtain ⟨ι, b, hb⟩ := compact_basis π J hπ hn hm
  have h (z : Z) : IsContinuousRepresentation ((ρ z).comp J.subtype) := by rw [he]; exact hπ
  refine entire_integrated_trace R ρ hρ hB hd μ J.subtype continuous_subtype_val h b
    (le_max_right C 0) ?_ f
  intro z w s
  simp only [he]
  exact hb w s

/-- The integrated operators in the fixed compact picture are trace class and
have entire trace. The basis used for compact averaging is chosen at zero. -/
theorem common_trace (hR : R.IsInnerType) (hirr : σ.IsIrreducible) (hu : σ.IsUnitary)
    [MeasurableSpace G] [BorelSpace G] (μ : Measure G) [μ.IsHaarMeasure]
    (f : GlobalTestFunction R) :
    (∀ ν, IsTraceClass (integratedCompactSupportAction (action P σ ν) (continuous_action P σ ν) μ
      (globalTestWeight R f))) ∧ Differentiable ℂ (fun ν => operatorTrace
        (integratedCompactSupportAction (action P σ ν) (continuous_action P σ ν) μ
          (globalTestWeight R f))) := by
  let : FiniteDimensional ℂ P.ComplexDual := (ComplexDual.coordinates P).symm.finiteDimensional
  let π := P.normalizedInductionRep σ 0
  have hb := inductionTypeBound_of_irreducibleUnitaryMultiplicity.{u,v,w}
    irreducibleUnitaryMultiplicity.{u,v,w} P σ hu hirr
  let C := hb.choose
  have hC := hb.choose_spec
  have hm : HasCompactTypeMultiplicityBound π K C := (hC 0).2
  exact trace_of_fixed_compact π K (P.isContinuousRepresentation_normalizedInductionRep σ 0)
    (fun k => norm_zero_action P σ hR hu k) hm
    (action P σ) (continuous_action P σ) (action_compact P σ) (action_bound P σ hR hu)
    (differentiable_coefficient P σ) μ f

end Langlands.RealReductive.InducedTrace
