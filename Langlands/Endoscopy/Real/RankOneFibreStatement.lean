import Langlands.Analysis.OperatorTraceFiniteCompression
import Langlands.Endoscopy.Real.EvenOuterPacketStatement
import Langlands.Representation.RealReductive.Vogan.PrincipalSeries

/-! # The extension fibre of a one-dimensional invariant representation -/

noncomputable section

open MeasureTheory SemidirectProduct Langlands.RealReductive Langlands.Analysis.OperatorIdeals
open scoped InnerProductSpace

namespace Langlands.Endoscopy.Real

universe u v t d

variable {G : Type u} [Group G] [TopologicalSpace G] {A : Type v} [Group A]
  [TopologicalSpace A] [DiscreteTopology A] {C : Type t} [CommGroup C]
  {D : Type d} [Group D] (φ : A →* MulAut G) (ξ : G →ₜ* ℂˣ)
  (hi : ∀ a g, ξ (φ a g) = ξ g)

/-- The Hilbert line with its given continuous character. -/
abbrev characterLine := HilbertRepresentation.ofCharacter ξ.toMonoidHom ξ.continuous

/-- Extend an invariant character by the specified action on components. -/
def extendLine (ν : A →* ℂˣ) : (G ⋊[φ] A) →ₜ* ℂˣ where
  toMonoidHom := SemidirectProduct.lift ξ.toMonoidHom ν (by
    intro a
    apply MonoidHom.ext
    intro g
    change ξ (φ a g) = ν a * ξ g * (ν a)⁻¹
    rw [hi, mul_comm (ν a), mul_inv_cancel_right])
  continuous_toFun := (ξ.continuous.comp (continuous_left φ)).mul
    ((continuous_of_discreteTopology (f := ν)).comp (continuous_right φ))

/-- Use the inverse component identification to pair the label with an
extension of the line. The refined labels are inflated along `p`. -/
def lineFibre (q : C ≃* A) (p : D →* C) : RefinedFibre.{u,v,0,d,t} φ D where
  Index := ComponentExtension q.toMonoidHom 1
  V _ := ℂ
  label l := characterRepresentation (l.val.comp p)
  rep l := characterLine (extendLine φ ξ hi (l.val.comp q.symm.toMonoidHom))

theorem characterLine_irreducible : (characterLine ξ).IsIrreducible := by
  refine ⟨inferInstanceAs (Nontrivial ℂ), ?_⟩
  intro W _ _
  exact eq_bot_or_eq_top (show Submodule ℂ ℂ from W)

theorem characterLine_unitary (hξ : ∀ g, ξ g ^ 2 = 1) : (characterLine ξ).IsUnitary := by
  intro g x y
  change ℂ at x y
  have h : (ξ g : ℂ) ^ 2 = 1 := by rw [← Units.val_pow_eq_pow_val, hξ, Units.val_one]
  change ⟪(ξ g : ℂ) * (x : ℂ), (ξ g : ℂ) * (y : ℂ)⟫_ℂ = ⟪(x : ℂ), (y : ℂ)⟫_ℂ
  rcases sq_eq_one_iff.mp h with h | h <;> simp [h]

/-- A scalar integral is the operator trace on the line. -/
theorem characterLine_trace (H : Subgroup G) [MeasurableSpace H] [BorelSpace H]
    (μ : Measure H) (f : G → ℂ) (hf : Integrable (fun h : H => f h * (ξ h : ℂ)) μ) :
    HasTraceOn (characterLine ξ).action H μ f (∫ h : H, f h * (ξ h : ℂ) ∂μ) := by
  let T : ℂ →L[ℂ] ℂ := (∫ h : H, f h * (ξ h : ℂ) ∂μ) • ContinuousLinearMap.id ℂ ℂ
  refine ⟨T, isTraceClass_of_finiteDimensional T, ?_, ?_⟩
  · change operatorTrace T = _
    rw [operatorTrace_eq_sum_diagonal (OrthonormalBasis.singleton Unit ℂ)]
    simp [T, RCLike.inner_apply]
  · intro x
    change ℂ at x
    change Integrable (fun h : H => f h * ((ξ h : ℂ) * (x : ℂ))) μ ∧
      (∫ h : H, f h * (ξ h : ℂ) ∂μ) * (x : ℂ) = ∫ h : H, f h * ((ξ h : ℂ) * (x : ℂ)) ∂μ
    simp only [← mul_assoc]
    exact ⟨hf.mul_const _, (integral_mul_const _ _).symm⟩

/-- The inverse in the dual character gives the original scalar. -/
theorem scalar_dual_character (ν : D →* ℂˣ) (r : D) :
    (characterRepresentation ν).dual.character r⁻¹ = (ν r : ℂ) := by
  rw [Representation.char_dual, inv_inv]
  change LinearMap.trace ℂ ℂ ((ν r : ℂ) • (1 : Module.End ℂ ℂ)) = _
  rw [map_smul, LinearMap.trace_one, Module.finrank_self]
  simp

/-- For every label the weighted operator acts on the line by the same scalar. -/
theorem lineFibre_operator (q : C ≃* A) (p : D →* C) (r : D) (ε : A →* ℂˣ)
    (l : (lineFibre φ ξ hi q p).Index) :
    let B := lineFibre φ ξ hi q p
    let a := (q (p r))⁻¹
    (B.label l).dual.character r⁻¹ • ((ε a : ℂ) • (B.rep l).action (inr a)) =
      (ε a : ℂ) • ContinuousLinearMap.id ℂ (B.rep l).Space := by
  change ComponentExtension q.toMonoidHom 1 at l
  change (characterRepresentation (l.val.comp p)).dual.character r⁻¹ •
    ((ε (q (p r))⁻¹ : ℂ) • (((ξ 1 * l.val (q.symm (q (p r))⁻¹) : ℂˣ) : ℂ) •
    ContinuousLinearMap.id ℂ ℂ)) = (ε (q (p r))⁻¹ : ℂ) • ContinuousLinearMap.id ℂ ℂ
  rw [scalar_dual_character, MonoidHom.comp_apply, map_one, one_mul, map_inv q.symm,
    q.symm_apply_apply, map_inv l.val, smul_comm, smul_smul (l.val (p r) : ℂ),
    ← Units.val_mul, mul_inv_cancel,
    Units.val_one, one_smul]

/-- For component projection an isomorphism, the rank one matching satisfies
containment and twist equivariance. The corrected weighted trace on any
component is the ordinary scalar integral times the correction there. -/
def RankOneFibreStatement : Prop :=
  ∀ {G : Type u} [Group G] [TopologicalSpace G] {A : Type v} [Group A]
    [TopologicalSpace A] [DiscreteTopology A] (_ : ∀ a : A, a ^ 2 = 1)
    {C : Type t} [CommGroup C] {D : Type d} [Group D]
    (φ : A →* MulAut G) (ξ : G →ₜ* ℂˣ) (_ : ∀ g, ξ g ^ 2 = 1)
    (hi : ∀ a g, ξ (φ a g) = ξ g) (q : C ≃* A) (p : D →* C), Function.Surjective p →
    let B := lineFibre φ ξ hi q p
    B.IsCorrespondence p q.toMonoidHom 1 (characterLine ξ) ∧
    ∀ (H : Subgroup G) [MeasurableSpace H] [BorelSpace H] (μ : Measure H) (f : G → ℂ),
      Integrable (fun h : H => f h * (ξ h : ℂ)) μ →
      ∀ (r : D) (ε : A →* ℂˣ) (l : B.Index),
        let a := (q (p r))⁻¹
        HasTwistedTraceOn ((B.rep l).action.comp inl) H μ f
          ((B.label l).dual.character r⁻¹ • ((ε a : ℂ) • (B.rep l).action (inr a)))
          ((ε a : ℂ) * ∫ h : H, f h * (ξ h : ℂ) ∂μ)

end Langlands.Endoscopy.Real
