import Langlands.Endoscopy.GenericIntertwining.ArchimedeanFlatDerivative
import Langlands.Analysis.Meromorphic.EntireSaturation

/-! # Holomorphic families of translated evaluations on smooth induction -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace Langlands.Endoscopy.GenericIntertwining.SmoothModel

open Langlands.RealReductive Langlands.Analysis.Meromorphic Module
open scoped _root_.Topology

universe u v b i a

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G]
  [TopologicalSpace G] [IsTopologicalGroup G] {R : RealReductiveGroup 𝔸 G}
  {P : ParabolicPair R} {σ : HilbertRepresentation.{v,b} P.zeroLeviSubgroup}
  {Z : Type i} [NormedAddCommGroup Z] [NormedSpace ℂ Z]
  {V : Type a} [NormedAddCommGroup V] [NormedSpace ℂ V]
  {p q : Z → P.ComplexDual} {U : Set Z} {ν : P.ComplexDual}

local notation "K" => R.maximalCompact
local notation "I" => P.normalizedInductionSmooth σ

/-- The compact restriction of the orbit of an evaluation. -/
def evalCompact (hσ : σ.IsUnitary) {L : I ν →ₗ[ℂ] V}
    (hL : Continuous[P.smoothInductionTopology σ ν, inferInstance] L) :
    I ν →ₗ[ℂ] C(K, V) where
  toFun F := ⟨fun k => L (Ind P σ ν (k : G)⁻¹ F), by
    let : TopologicalSpace ↥(I ν) := P.smoothInductionTopology σ ν
    exact hL.comp ((P.continuous_smoothInductionTranslation σ ν hσ).comp
      (continuous_subtype_val.inv.prodMk continuous_const))⟩
  map_add' F H := ContinuousMap.ext fun k =>
    (congrArg L (map_add (Ind P σ ν (k : G)⁻¹) F H)).trans (map_add L _ _)
  map_smul' c F := ContinuousMap.ext fun k =>
    (congrArg L (map_smul (Ind P σ ν (k : G)⁻¹) c F)).trans (map_smul L _ _)

@[simp] theorem evalCompact_apply (hσ : σ.IsUnitary) {L : I ν →ₗ[ℂ] V}
    (hL : Continuous[P.smoothInductionTopology σ ν, inferInstance] L)
    (H : I ν) (k : K) : evalCompact hσ hL H k = L (Ind P σ ν (k : G)⁻¹ H) := rfl

/-- Continuity of each evaluation, weak holomorphy of every translate on flat
inputs, and weak holomorphy with values in continuous functions on the compact. -/
structure RegularEvaluation (hσ : σ.IsUnitary) (p : Z → P.ComplexDual) (U : Set Z)
    (L : ∀ z, I (p z) →ₗ[ℂ] V) : Prop where
  cont : ∀ z, Continuous[P.smoothInductionTopology σ (p z), inferInstance] (L z)
  point : ∀ {x} (H : I x) (g : G) (D : V →L[ℂ] ℂ),
    DifferentiableOn ℂ (fun z =>
      D (L z (Ind P σ (p z) g⁻¹ (flatTransport σ x (p z) H)))) U
  compact : ∀ {x} (H : I x) (D : C(K, V) →L[ℂ] ℂ),
    DifferentiableOn ℂ (fun z =>
      D (evalCompact hσ (cont z) (flatTransport σ x (p z) H))) U

namespace RegularEvaluation

variable {hσ : σ.IsUnitary}
  {L M : ∀ z : Z, P.normalizedInductionSmooth σ (p z) →ₗ[ℂ] V}

theorem point_combination (h : RegularEvaluation hσ p U L)
    {F} (hF : FlatCombination σ p F) (g : G) (D : V →L[ℂ] ℂ) :
    DifferentiableOn ℂ (fun z => D (L z (Ind P σ (p z) g⁻¹ (F z)))) U :=
  hF.differentiableOn (fun z => D.toLinearMap.comp ((L z).comp (Ind P σ (p z) g⁻¹)))
    (fun H => h.point H g D)

theorem compact_combination (h : RegularEvaluation hσ p U L)
    {F} (hF : FlatCombination σ p F) (D : C(K, V) →L[ℂ] ℂ) :
    DifferentiableOn ℂ (fun z => D (evalCompact hσ (h.cont z) (F z))) U :=
  hF.differentiableOn (fun z => D.toLinearMap.comp (evalCompact hσ (h.cont z)))
    (fun H => h.compact H D)

protected theorem zero :
    RegularEvaluation hσ p U (0 : ∀ z, I (p z) →ₗ[ℂ] V) where
  cont z := @continuous_const _ _ (P.smoothInductionTopology σ (p z)) _ 0
  point H g D := differentiableOn_const (D 0)
  compact H D := by
    refine (differentiableOn_const (D 0)).congr fun z _ => ?_
    exact congrArg D (ContinuousMap.ext fun _ => rfl)

theorem add (h : RegularEvaluation hσ p U L) (h' : RegularEvaluation hσ p U M) :
    RegularEvaluation hσ p U (L + M) where
  cont z := by
    let : TopologicalSpace ↥(I (p z)) := P.smoothInductionTopology σ (p z)
    exact (h.cont z).add (h'.cont z)
  point H g D := by
    simp only [Pi.add_apply, LinearMap.add_apply, map_add]
    exact (h.point H g D).add (h'.point H g D)
  compact H D := by
    refine ((h.compact H D).add (h'.compact H D)).congr fun z _ => ?_
    exact map_add D (evalCompact hσ (h.cont z) (flatTransport σ _ _ H))
      (evalCompact hσ (h'.cont z) (flatTransport σ _ _ H))

theorem smul (h : RegularEvaluation hσ p U L) {c : Z → ℂ} (hc : Differentiable ℂ c) :
    RegularEvaluation hσ p U (fun z => c z • L z) where
  cont z := by
    let : TopologicalSpace ↥(I (p z)) := P.smoothInductionTopology σ (p z)
    exact (h.cont z).const_smul (c z)
  point H g D := by
    simp only [LinearMap.smul_apply, map_smul]
    exact hc.differentiableOn.smul (h.point H g D)
  compact H D := by
    refine (hc.differentiableOn.smul (h.compact H D)).congr fun z _ => ?_
    exact map_smul D (c z) (evalCompact hσ (h.cont z) (flatTransport σ _ _ H))

private def mulCompact (c : C(K, ℂ)) : C(K, V) →L[ℂ] C(K, V) :=
  let A : C(K, V) →ₗ[ℂ] C(K, V) :=
    { toFun := fun f => c • f
      map_add' := fun f g => ContinuousMap.ext fun k => smul_add (c k) (f k) (g k)
      map_smul' := fun a f => ContinuousMap.ext fun k => smul_comm (c k) a (f k) }
  A.mkContinuous ‖c‖ fun f => by
    refine (ContinuousMap.norm_le _ (mul_nonneg (norm_nonneg _) (norm_nonneg _))).mpr fun k => ?_
    exact (norm_smul_le (c k) (f k)).trans
      (mul_le_mul (c.norm_coe_le_norm k) (f.norm_coe_le_norm k) (norm_nonneg _) (norm_nonneg _))

/-- A change of input is allowed when its conjugate by each translate preserves
the entire span of flat sections, with a finite continuous expansion on `K`. -/
theorem precomp (h : RegularEvaluation hσ p U L)
    (A : ∀ z, I (q z) →ₗ[ℂ] I (p z))
    (hA : ∀ z, Continuous[P.smoothInductionTopology σ (q z),
      P.smoothInductionTopology σ (p z)] (A z))
    (hg : ∀ {x} (H : I x) (g : G), ∃ F, FlatCombination σ p F ∧ ∀ z,
      A z (Ind P σ (q z) g⁻¹ (flatTransport σ x (q z) H)) =
        Ind P σ (p z) g⁻¹ (F z))
    (hk : ∀ {x} (H : I x), ∃ (n : ℕ) (c : Fin n → C(K, ℂ))
        (F : Fin n → ∀ z, I (p z)), (∀ i, FlatCombination σ p (F i)) ∧ ∀ z (k : K),
      A z (Ind P σ (q z) (k : G)⁻¹ (flatTransport σ x (q z) H)) =
        ∑ i, c i k • Ind P σ (p z) (k : G)⁻¹ (F i z)) :
    RegularEvaluation hσ q U (fun z => (L z).comp (A z)) where
  cont z := by
    let : TopologicalSpace ↥(I (q z)) := P.smoothInductionTopology σ (q z)
    let : TopologicalSpace ↥(I (p z)) := P.smoothInductionTopology σ (p z)
    exact (h.cont z).comp (hA z)
  point H g D := by
    obtain ⟨F, hF, he⟩ := hg H g
    refine (h.point_combination hF g D).congr fun z _ => ?_
    rw [LinearMap.comp_apply, he]
  compact H D := by
    obtain ⟨n, c, F, hF, he⟩ := hk H
    have hd := DifferentiableOn.fun_sum (u := Finset.univ) fun i _ =>
      h.compact_combination (hF i) (D.comp (mulCompact (c i)))
    refine hd.congr fun z _ => ?_
    simp only [ContinuousLinearMap.comp_apply, ← map_sum]
    apply congrArg D
    ext k
    rw [evalCompact_apply, LinearMap.comp_apply, he, map_sum, ContinuousMap.sum_apply]
    exact Finset.sum_congr rfl fun i _ => map_smul (L z) _ _

end RegularEvaluation

section Shift

variable (hσ : σ.IsUnitary)

include hσ in
theorem indDerivative_translate (ν : P.ComplexDual) (X : R.lieAlgebra) (g : G) (F : I ν) :
    indDerivative σ ν X (Ind P σ ν g⁻¹ F) =
      Ind P σ ν g⁻¹ (indDerivative σ ν (R.adjoint g X) F) := by
  let : TopologicalSpace ↥(I ν) := P.smoothInductionTopology σ ν
  let φ := P.smoothInductionToHilbert σ ν hσ
  let π := P.normalizedInduction σ ν
  have hi : Function.Injective φ := (P.smoothInductionHilbertEquiv σ ν hσ).injective
  have he (H : I ν) : φ (Ind P σ ν g⁻¹ H) = HilbertSmooth.action R π g⁻¹ (φ H) :=
    P.smoothInductionHilbertEquiv_apply_action σ ν hσ _ _
  have hd (Y : R.lieAlgebra) (H : I ν) :
      φ (indDerivative σ ν Y H) = HilbertSmooth.operator R π Y (φ H) :=
    (P.operator_smoothInductionToHilbert σ ν hσ _ _).symm
  apply hi
  rw [hd, he, HilbertSmooth.operator_action, inv_inv, he, hd]

include hσ in
theorem indDerivative_expand (ν : P.ComplexDual) {n : ℕ} (B : Basis (Fin n) ℝ ↥R.lieAlgebra)
    (X : R.lieAlgebra) (F : I ν) :
    indDerivative σ ν X F = ∑ i, (B.coord i X : ℂ) • indDerivative σ ν (B i) F := by
  let : TopologicalSpace ↥(I ν) := P.smoothInductionTopology σ ν
  let φ := P.smoothInductionToHilbert σ ν hσ
  have hi : Function.Injective φ := (P.smoothInductionHilbertEquiv σ ν hσ).injective
  have hd (Y : R.lieAlgebra) :
      φ (indDerivative σ ν Y F) = HilbertSmooth.operator R (P.normalizedInduction σ ν) Y (φ F) :=
    (P.operator_smoothInductionToHilbert σ ν hσ _ _).symm
  apply hi
  simp only [map_sum, map_smul, hd, Complex.coe_smul]
  exact HilbertSmooth.operator_eq_sum R _ B X (φ F)

theorem RegularEvaluation.derivative {hσ : σ.IsUnitary} {L : ∀ z, I (p z) →ₗ[ℂ] V}
    (h : RegularEvaluation hσ p U L) (hp : Differentiable ℂ p) (X : R.lieAlgebra) :
    RegularEvaluation hσ p U (fun z => (L z).comp (indDerivative σ (p z) X)) := by
  refine h.precomp _ (fun z => continuous_indDerivative σ (p z) X) ?_ ?_
  · intro x H g
    have hH : FlatCombination σ p (fun z => flatTransport σ x (p z) H) := .flat H
    exact ⟨_, hH.derivative hp (R.adjoint g X), fun z => indDerivative_translate hσ _ X g _⟩
  intro x H
  let B := Module.finBasis ℝ ↥R.lieAlgebra
  let c : Fin (finrank ℝ ↥R.lieAlgebra) → C(K, ℂ) := fun i =>
    ⟨fun k => B.coord i (R.adjoint k X),
      (R.continuous_apply_adjoint (Complex.ofRealCLM.toLinearMap.comp (B.coord i)) X).comp
        continuous_subtype_val⟩
  have hH : FlatCombination σ p (fun z => flatTransport σ x (p z) H) := .flat H
  refine ⟨_, c, _, fun i => hH.derivative hp (B i), ?_⟩
  intro z k
  rw [indDerivative_translate hσ, indDerivative_expand hσ _ B, map_sum]
  exact Finset.sum_congr rfl fun i _ => map_smul _ _ _

/-- Families admitting a regular translated evaluation on `U` agreeing on `U₀`. -/
def extendibleEvaluations (p : Z → P.ComplexDual) (U₀ U : Set Z) (V : Type a)
    [NormedAddCommGroup V] [NormedSpace ℂ V] (hσ : σ.IsUnitary) :
    Submodule ℂ (∀ z, I (p z) →ₗ[ℂ] V) where
  carrier := {L | ∃ M, RegularEvaluation hσ p U M ∧ ∀ ⦃z⦄, z ∈ U₀ → L z = M z}
  zero_mem' := ⟨0, .zero, fun _ _ => rfl⟩
  add_mem' := by
    rintro L M ⟨L', hL, he⟩ ⟨M', hM, hf⟩
    exact ⟨_, hL.add hM, fun z hz => congrArg₂ (· + ·) (he hz) (hf hz)⟩
  smul_mem' := by
    rintro c L ⟨L', hL, he⟩
    exact ⟨_, hL.smul (differentiable_const c), fun z hz => congrArg (c • ·) (he hz)⟩

theorem entireStable_extendibleEvaluations (p : Z → P.ComplexDual) (U₀ U : Set Z)
    (V : Type a) [NormedAddCommGroup V] [NormedSpace ℂ V] :
    EntireStable (extendibleEvaluations p U₀ U V hσ) := by
  rintro c hc L ⟨M, hM, he⟩
  exact ⟨_, hM.smul hc, fun z hz => congrArg (c z • ·) (he hz)⟩

theorem derivative_mem_extendibleEvaluations {U₀ : Set Z}
    (hp : Differentiable ℂ p) (X : R.lieAlgebra)
    {L : ∀ z, I (p z) →ₗ[ℂ] V} (hL : L ∈ extendibleEvaluations p U₀ U V hσ) :
    (fun z => (L z).comp (indDerivative σ (p z) X)) ∈ extendibleEvaluations p U₀ U V hσ := by
  obtain ⟨M, hM, he⟩ := hL
  exact ⟨_, hM.derivative hp X, fun z hz => congrArg (fun A => LinearMap.comp A
    (indDerivative σ (p z) X)) (he hz)⟩

end Shift

end Langlands.Endoscopy.GenericIntertwining.SmoothModel
