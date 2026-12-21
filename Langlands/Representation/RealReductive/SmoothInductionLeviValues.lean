import Langlands.Representation.RealReductive.SmoothInductionHilbertEquiv
import Langlands.Representation.RealReductive.ParabolicEvaluation
import Langlands.Representation.RealReductive.ZeroLeviLieAlgebraProof

/-! # Smooth induction with values in smooth inducing vectors -/

set_option autoImplicit false
noncomputable section

namespace Langlands.RealReductive.ParabolicPair

open Langlands.Archimedean Function _root_.Topology
open scoped _root_.Topology

universe u v b

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
  [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {R : RealReductiveGroup 𝔸 G} (P : ParabolicPair R)
  (σ : HilbertRepresentation.{v,b} P.zeroLeviSubgroup) (ν : P.ComplexDual)

local notation "S" => P.normalizedInductionSmooth σ ν
local notation "p₀" => MonoidHom.id G
local notation "hp₀" => isFiniteCentralCover_id G
local notation "K" => R.maximalCompact
local notation "γ" => R.coverOneParameter p₀

local instance : CompactSpace ↥(R.coverMaximalCompact p₀) := inferInstanceAs (CompactSpace ↥K)

open MeasureTheory HilbertSmooth Multiplicative

attribute [local instance] RealReductiveGroup.maximalCompactMeasurableSpace
  RealReductiveGroup.maximalCompactBorelSpace

local notation "μ" => R.maximalCompactHaar
local notation "LpK" => Lp σ.Space 2 μ
local notation "π" => P.normalizedInduction σ ν
local notation "V" => P.normalizedInductionSpace σ ν
local notation "H" => HilbertSmooth R π
local notation "𝔨" => R.realKAlgebra
local notation "J" => ContinuousMap.toLp (E := σ.Space) 2 μ ℂ

set_option maxHeartbeats 650000

open Filter

/-- Smoothness by continuous iterated right derivatives, taking all limits in the
specified real topological vector space. -/
def SmoothIntoAlong {A I E : Type*} [Group A] [TopologicalSpace A]
    [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
    (δ : I → Multiplicative ℝ →* A) (f : A → E) : Prop :=
  ∃ D : List I → A → E, D [] = f ∧ (∀ w, Continuous (D w)) ∧
    ∀ i w g, Tendsto (fun t : ℝ => t⁻¹ • (D w (g * δ i (ofAdd t)) - D w g))
      (𝓝[≠] 0) (𝓝 (D (i :: w) g))

theorem SmoothIntoAlong.map {A I E B : Type*} [Group A] [TopologicalSpace A]
    [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
    [NormedAddCommGroup B] [NormedSpace ℝ B]
    {δ : I → Multiplicative ℝ →* A} {f : A → E} (hf : SmoothIntoAlong δ f) (L : E →L[ℝ] B) :
    IsSmoothAlong δ (fun g => L (f g)) := by
  obtain ⟨D, rfl, hc, hd⟩ := hf
  refine ⟨fun w g => L (D w g), rfl, fun w => L.continuous.comp (hc w), fun i w g => ?_⟩
  apply hasDerivAt_iff_tendsto_slope.mpr
  refine ((L.continuous.tendsto _).comp (hd i w g)).congr fun t => ?_
  simp only [Function.comp_apply, slope_def_module, map_smul, map_sub, sub_zero, ofAdd_zero,
    map_one, mul_one]

local notation "U" => HilbertSmooth P.zeroLevi σ
local notation "L₀" => P.smoothHilbertEvaluation σ ν
local notation "d₀" => P.zeroLeviLieMap Langlands.RealReductive.zeroLeviLieAlgebra

theorem smoothHilbertEvaluation_zeroLevi (m : P.zeroLeviSubgroup) (x : H) :
    L₀ (action R π (m : G) x) = σ.action m (L₀ x) := by
  have h := apply_mul_of_mem_normalizedInductionSmooth
    (P.smoothInductionReconstruct σ ν x).property 1 (m⁻¹ : P.zeroLeviSubgroup) (m⁻¹).property
  change (P.smoothInductionReconstruct σ ν x).val (1 * ↑(m⁻¹)) =
    σ.action (m⁻¹)⁻¹ ((P.smoothInductionReconstruct σ ν x).val 1) at h
  simpa only [one_mul, P.smoothInductionReconstruct_apply, Subgroup.coe_inv, inv_inv,
    inv_one, map_one, Module.End.one_apply] using h

theorem hasLieDerivative_smoothHilbertEvaluation (X : P.zeroLevi.lieAlgebra) (x : H) :
    HasLieDerivativeFrechet P.zeroLevi σ.toFrechet X (L₀ x) (L₀ (operator R π (d₀ X) x)) := by
  refine (((L₀).continuous.tendsto _).comp (tendsto_action R π (d₀ X) x)).congr fun t => ?_
  change L₀ (t⁻¹ • (action R π (R.exp (t • d₀ X)) x - x)) =
    t⁻¹ • (σ.action (P.zeroLevi.exp (t • X)) (L₀ x) - L₀ x)
  rw [ContinuousLinearMap.map_smul_of_tower, map_sub, ← map_smul, P.exp_zeroLeviLieMap,
    P.smoothHilbertEvaluation_zeroLevi]

theorem smoothHilbertEvaluation_mem (x : H) : L₀ x ∈ smoothVectorsFrechet P.zeroLevi σ.toFrechet := by
  let T : H →ₗ[ℂ] σ.toFrechet.Space := (L₀).toLinearMap
  have h : LinearMap.range T ≤ smoothVectorsFrechet P.zeroLevi σ.toFrechet := by
    apply le_smoothVectorsFrechet
    rintro _ ⟨y, rfl⟩ X
    exact ⟨T (operator R π (d₀ X) y), ⟨_, rfl⟩, P.hasLieDerivative_smoothHilbertEvaluation σ ν X y⟩
  exact h ⟨x, rfl⟩

/-- Evaluation at the identity with values in the smooth vectors of the inducing data. -/
def smoothLeviEvaluation : H →L[ℂ] U := by
  let T : H →ₗ[ℂ] U := (toSmooth P.zeroLevi σ).symm.toLinearMap.comp
    ((L₀).toLinearMap.codRestrict _ (P.smoothHilbertEvaluation_mem σ ν))
  have hD (X : P.zeroLevi.lieAlgebra) (x : H) :
      operator P.zeroLevi σ X (T x) = T (operator R π (d₀ X) x) :=
    (toSmooth P.zeroLevi σ).injective (Subtype.ext
      (P.hasLieDerivative_smoothHilbertEvaluation σ ν X x).lieDerivativeFrechet_eq)
  refine ⟨T, (HilbertSmooth.continuous_iff P.zeroLevi σ).mpr fun w => ?_⟩
  induction w using List.reverseRecOn with
  | nil => exact (L₀).continuous
  | append_singleton w X ih =>
    simp only [← derivative_operator]
    exact (ih.comp (continuous_operator R π (d₀ X))).congr fun x =>
      congrArg (derivative P.zeroLevi σ w) (hD X x).symm

theorem smoothIntoAlong_inverse_action (ρ : HilbertRepresentation.{v,b} G)
    {E : Type*} [AddCommGroup E] [Module ℂ E] [Module ℝ E] [IsScalarTower ℝ ℂ E]
    [TopologicalSpace E] (L : HilbertSmooth R ρ →L[ℂ] E) (x : HilbertSmooth R ρ) :
    SmoothIntoAlong γ (fun g => L (action R ρ g⁻¹ x)) := by
  refine ⟨fun w g => L (inverseWord R ρ w (action R ρ g⁻¹ x)), rfl, fun w => ?_, fun X w g => ?_⟩
  · exact (L.comp (inverseWord R ρ w)).continuous.comp ((HilbertSmooth.continuous_action R ρ).comp
      (continuous_inv.prodMk continuous_const))
  · let B := L.comp (inverseWord R ρ w)
    refine ((B.continuous.tendsto (operator R ρ (-X) (action R ρ g⁻¹ x))).comp
      (tendsto_action R ρ (-X) (action R ρ g⁻¹ x))).congr fun t => ?_
    change B (t⁻¹ • (action R ρ (R.exp (t • -X)) (action R ρ g⁻¹ x) - action R ρ g⁻¹ x)) =
      t⁻¹ • (B (action R ρ (g * γ X (ofAdd t))⁻¹ x) - B (action R ρ g⁻¹ x))
    simp only [RealReductiveGroup.coverOneParameter, oneParameterLift_id_apply, mul_inv_rev, map_mul,
      Module.End.mul_apply, smul_neg, R.exp_neg, ContinuousLinearMap.map_smul_of_tower, map_sub]

variable (hσ : σ.IsUnitary)

/-- A section taking values in the smooth inducing space. -/
def smoothInductionLeviValues (F : S) (g : G) : U :=
  P.smoothLeviEvaluation σ ν (action R π g⁻¹ (P.smoothInductionHilbertEquiv σ ν hσ F))

theorem smoothIntoAlong_smoothInductionLeviValues (F : S) :
    SmoothIntoAlong γ (P.smoothInductionLeviValues σ ν hσ F) :=
  smoothIntoAlong_inverse_action π (P.smoothLeviEvaluation σ ν) _

theorem smoothInductionLeviValues_apply (F : S) (g : G) :
    derivative P.zeroLevi σ [] (P.smoothInductionLeviValues σ ν hσ F g) = F.val g := by
  let : TopologicalSpace ↥S := P.smoothInductionTopology σ ν
  let e : S ≃L[ℂ] H := P.smoothInductionHilbertEquiv σ ν hσ
  exact congrArg (fun A : S => A.val g) (e.symm_apply_apply F)

include hσ in
theorem smoothIntoAlong_of_mem_normalizedInductionSmooth (f : G → U)
    (hf : (fun g => derivative P.zeroLevi σ [] (f g)) ∈ S) : SmoothIntoAlong γ f := by
  let F : S := ⟨_, hf⟩
  have he : P.smoothInductionLeviValues σ ν hσ F = f := by
    funext g
    exact (toSmooth P.zeroLevi σ).injective (Subtype.ext
      (P.smoothInductionLeviValues_apply σ ν hσ F g))
  exact he ▸ P.smoothIntoAlong_smoothInductionLeviValues σ ν hσ F

include hσ in
theorem smoothIntoAlong_iff_of_covariant (f : G → U)
    (hc : ∀ (g : G) (s : P.inducingSubgroup), derivative P.zeroLevi σ [] (f (g * s)) =
      P.inducingRep σ ν s⁻¹ (derivative P.zeroLevi σ [] (f g))) :
    SmoothIntoAlong γ f ↔ IsSmoothAlong γ (fun g => derivative P.zeroLevi σ [] (f g)) := by
  refine ⟨fun h => h.map ((derivative P.zeroLevi σ []).restrictScalars ℝ), fun h => ?_⟩
  exact P.smoothIntoAlong_of_mem_normalizedInductionSmooth σ ν hσ f
    (P.mem_normalizedInductionSmooth_of_covariant σ ν h hc)

end Langlands.RealReductive.ParabolicPair
