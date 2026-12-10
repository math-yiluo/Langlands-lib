import Langlands.Representation.RealReductive.CoefficientAsymptoticsStatement
import Mathlib.LinearAlgebra.Dual.Basis

/-! # Evaluation on the space of compact translates -/

noncomputable section

open scoped ContDiff Manifold
open Module

set_option autoImplicit false

namespace Langlands.RealReductive

universe u v i

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸]
  {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {R : RealReductiveGroup 𝔸 G}

/-- The subspace spanned by the left and right compact translates of a function. -/
def compactTranslateSpace (R : RealReductiveGroup 𝔸 G) (f : G → ℂ) :
    Submodule ℂ (G → ℂ) :=
  Submodule.span ℂ (Set.range fun k : R.maximalCompact × R.maximalCompact =>
    fun g => f ((k.1 : G) * g * (k.2 : G)))

variable (f : G → ℂ)

/-- Left and right pullback on scalar functions. -/
def biTranslate (a b : G) : (G → ℂ) ≃ₗ[ℂ] (G → ℂ) where
  toFun w g := w (a * g * b)
  invFun w g := w (a⁻¹ * g * b⁻¹)
  left_inv w := funext fun g => by simp [← mul_assoc]
  right_inv w := funext fun g => by simp [← mul_assoc]
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

omit [TopologicalSpace G] [IsTopologicalGroup G] in
@[simp] theorem biTranslate_apply (a b : G) (w : G → ℂ) (g : G) :
    biTranslate a b w g = w (a * g * b) := rfl

theorem mem_compactTranslateSpace : f ∈ compactTranslateSpace R f := by
  apply Submodule.subset_span
  exact ⟨(1, 1), by ext g; simp⟩

theorem biTranslate_mem_compactTranslateSpace (k : R.maximalCompact × R.maximalCompact)
    {w : G → ℂ} (hw : w ∈ compactTranslateSpace R f) :
    biTranslate (k.1 : G) (k.2 : G) w ∈ compactTranslateSpace R f := by
  change w ∈ (compactTranslateSpace R f).comap
    (biTranslate (k.1 : G) (k.2 : G)).toLinearMap
  apply Submodule.span_le.mpr _ hw
  rintro _ ⟨l, rfl⟩
  change biTranslate (k.1 : G) (k.2 : G) _ ∈ compactTranslateSpace R f
  apply Submodule.subset_span
  exact ⟨(l.1 * k.1, k.2 * l.2), by ext g; simp [mul_assoc]⟩

/-- The action of `K × K` on the translate space by pullback along `g ↦ k₁⁻¹ g k₂`. -/
def compactTranslateRepresentation :
    Representation ℂ (R.maximalCompact × R.maximalCompact) (compactTranslateSpace R f) where
  toFun k :=
    { toFun := fun w => ⟨biTranslate (↑k.1⁻¹) (↑k.2) (w : G → ℂ),
        biTranslate_mem_compactTranslateSpace f (k.1⁻¹, k.2) w.2⟩
      map_add' _ _ := rfl
      map_smul' _ _ := rfl }
  map_one' := by
    ext w g
    change (w : G → ℂ) ((1 : G)⁻¹ * g * 1) = w.val g
    simp
  map_mul' k l := by
    ext w g
    change w.val ((((k.1 * l.1 : R.maximalCompact) : G)⁻¹) * g * ↑(k.2 * l.2)) =
      w.val ((l.1 : G)⁻¹ * ((k.1 : G)⁻¹ * g * (k.2 : G)) * (l.2 : G))
    simp [mul_assoc]

@[simp] theorem compactTranslateRepresentation_apply
    (k : R.maximalCompact × R.maximalCompact) (w : compactTranslateSpace R f) (g : G) :
    (compactTranslateRepresentation (R := R) f k w : G → ℂ) g =
      (w : G → ℂ) ((k.1 : G)⁻¹ * g * (k.2 : G)) := rfl

/-- Point evaluation as a vector in the dual of the space of compact translates. -/
def compactTranslateEvaluation (g : G) : Module.Dual ℂ (compactTranslateSpace R f) :=
  (LinearMap.proj g).comp (compactTranslateSpace R f).subtype

@[simp] theorem compactTranslateEvaluation_apply (g : G) (w : compactTranslateSpace R f) :
    compactTranslateEvaluation f g w = (w : G → ℂ) g := rfl

/-- Evaluation is equivariant for the dual compact action. -/
theorem compactTranslateEvaluation_mul (k : R.maximalCompact × R.maximalCompact) (g : G) :
    compactTranslateEvaluation (R := R) f ((k.1 : G)⁻¹ * g * (k.2 : G)) =
      (compactTranslateRepresentation (R := R) f).dual k⁻¹ (compactTranslateEvaluation f g) := by
  ext w
  simp [Module.Dual.transpose]

theorem exists_compactTranslateBasis (hf : IsKBifiniteFunction R f) :
    ∃ (b : Basis (Fin (Module.finrank ℂ (compactTranslateSpace R f))) ℂ
        (compactTranslateSpace R f))
      (k : Fin (Module.finrank ℂ (compactTranslateSpace R f)) →
        R.maximalCompact × R.maximalCompact),
      ∀ j g, (b j : G → ℂ) g = f (((k j).1 : G) * g * ((k j).2 : G)) := by
  let : FiniteDimensional ℂ (Submodule.span ℂ
      (Set.range fun k : R.maximalCompact × R.maximalCompact =>
        fun g => f ((k.1 : G) * g * (k.2 : G)))) := hf
  obtain ⟨q, hq, hspan, hind⟩ := Submodule.exists_fun_fin_finrank_span_eq ℂ
    (Set.range fun k : R.maximalCompact × R.maximalCompact =>
      fun g => f ((k.1 : G) * g * (k.2 : G)))
  choose k hk using hq
  change Submodule.span ℂ (Set.range q) = compactTranslateSpace R f at hspan
  refine ⟨(Basis.span hind).map (LinearEquiv.ofEq _ _ hspan), k, fun j g => ?_⟩
  change ((Basis.span hind j : G → ℂ) g) = _
  exact congrFun ((Basis.coe_span_apply hind j).trans (hk j).symm) g

section Smooth

local instance compactTranslateNormedRing : NormedRing 𝔸 := moduleNormedRing 𝔸
local instance compactTranslateNormedAlgebra : NormedAlgebra ℝ 𝔸 := moduleNormedAlgebra 𝔸
local instance compactTranslateExpCharts : ChartedSpace R.lieAlgebra G := R.expChartedSpace
local instance compactTranslateLieGroup : LieGroup (𝓘(ℝ, R.lieAlgebra)) ∞ G := R.lieGroup ∞

/-- Every translate is smooth when the original function is smooth. -/
theorem contMDiff_biTranslate (a b : G) {w : G → ℂ}
    (hw : ContMDiff 𝓘(ℝ, R.lieAlgebra) 𝓘(ℝ, ℂ) ∞ w) :
    ContMDiff 𝓘(ℝ, R.lieAlgebra) 𝓘(ℝ, ℂ) ∞ (biTranslate a b w) :=
  hw.comp ((contMDiff_const.mul contMDiff_id).mul contMDiff_const)

theorem contMDiff_of_mem_compactTranslateSpace
    (hf : ContMDiff 𝓘(ℝ, R.lieAlgebra) 𝓘(ℝ, ℂ) ∞ f)
    {w : G → ℂ} (hw : w ∈ compactTranslateSpace R f) :
    ContMDiff 𝓘(ℝ, R.lieAlgebra) 𝓘(ℝ, ℂ) ∞ w := by
  induction hw using Submodule.span_induction with
  | mem w hw =>
    rcases hw with ⟨k, rfl⟩
    exact contMDiff_biTranslate (k.1 : G) (k.2 : G) hf
  | zero => exact contMDiff_const
  | add w w' hw hw' hw₁ hw₂ => exact hw₁.add hw₂
  | smul c w hw hw' =>
    exact ((ContinuousLinearMap.mul ℝ ℂ c).contMDiff).comp hw'

/-- The evaluation map is smooth in any finite system of basis coordinates of the dual. -/
theorem contMDiff_compactTranslateEvaluation {ι : Type i} [Fintype ι] [DecidableEq ι]
    (b : Basis ι ℂ (compactTranslateSpace R f))
    (hf : ContMDiff 𝓘(ℝ, R.lieAlgebra) 𝓘(ℝ, ℂ) ∞ f) :
    ContMDiff 𝓘(ℝ, R.lieAlgebra) 𝓘(ℝ, ι → ℂ) ∞
      (fun g => b.dualBasis.equivFun (compactTranslateEvaluation f g)) := by
  apply contMDiff_pi_module_iff.mpr
  intro j
  simp only [Basis.dualBasis_equivFun, compactTranslateEvaluation_apply]
  exact contMDiff_of_mem_compactTranslateSpace f hf (b j).2

end Smooth

end Langlands.RealReductive
