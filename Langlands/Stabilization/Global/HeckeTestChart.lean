import Langlands.Stabilization.Global.HeckeJoint
import Langlands.Stabilization.Global.HeckeLevels
import Langlands.Stabilization.Spectral.AdelicUnitTest
import Langlands.Stabilization.Spectral.AdelicSpectralLabel

/-! # The two descriptions of tests on an adelic twisted space -/

noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Filter
open scoped CategoryTheory.MonObj Classical
open Langlands.Global Langlands.Global.AdelicGroupPoints
open Langlands.TraceFormula.TwistedDiscrete

namespace Langlands.Stabilization.Global
open Spectral

namespace HeckeStage

private theorem finite_columns {Row Col : Type} (f : Row → Col → ℂ)
    (h : FiniteDimensional ℂ (Submodule.span ℂ (Set.range f))) :
    FiniteDimensional ℂ (Submodule.span ℂ (Set.range fun j i => f i j)) := by
  let P := Submodule.span ℂ (Set.range f)
  let row (i : Row) : P := ⟨f i, Submodule.subset_span (Set.mem_range_self i)⟩
  let A : Module.Dual ℂ P →ₗ[ℂ] (Row → ℂ) :=
    { toFun := fun e i => e (row i)
      map_add' := by intros; rfl
      map_smul' := by intros; rfl }
  have sub : Submodule.span ℂ (Set.range fun j i => f i j) ≤ LinearMap.range A := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨j, rfl⟩
    exact ⟨(LinearMap.proj j).comp P.subtype, rfl⟩
  let _ : FiniteDimensional ℂ P := h
  exact FiniteDimensional.of_injective (Submodule.inclusion sub) (Submodule.inclusion_injective _)

/-- For the matrix of translations by compact elements, one may bound either
the span of the translated functions or the span of their pointwise evaluations. -/
theorem finite_rows_iff_columns {Row Col : Type} (f : Row → Col → ℂ) :
    FiniteDimensional ℂ (Submodule.span ℂ (Set.range f)) ↔
      FiniteDimensional ℂ (Submodule.span ℂ (Set.range fun j i => f i j)) :=
  ⟨finite_columns f, finite_columns (fun j i => f i j)⟩

/-- Identify the origin, compact groups and outside levels. The origin acts
on the infinite compact and preserves the finite adelic factor. -/
structure TestChart {F : Type} [Field F] [NumberField F]
    (X : HeckeStage F) [IsAffineHom X.G.X.hom] [LocallyOfFiniteType X.G.X.hom]
    (T : AdelicTwist F X.G) (K : AdelicLevels F X.G) : Prop where
  central : X.D.X = ⊥
  theta : ∀ x, X.D.θ x = Langlands.TraceFormula.AdelicGroupAutomorphism.adelicAut F T.theta x
  compact : T.K = X.D.K
  level : K.L = X.U.K
  infinite : Set.range (fun k : X.D.K => X.D.θ (ofInfinite F X.G k.val)) =
    Set.range (fun k : X.D.K => ofInfinite F X.G k.val)
  finite : ∃ φ : FiniteAdelicGroupPoints F X.G →ₜ* FiniteAdelicGroupPoints F X.G,
    ∀ x, X.D.θ (ofFinite F X.G x) = ofFinite F X.G (φ x)

end HeckeStage

/-- In a chart with trivial central subgroup both descriptions give exactly
the same functions, with simultaneous level and omitted-unit control. -/
def HeckeTestChartStatement : Prop :=
  HeckeLevelsStatement → AdelicUnitTestStatement →
  ∀ {F : Type} [Field F] [NumberField F]
    (X : HeckeStage F) [IsAffineHom X.G.X.hom] [LocallyOfFiniteType X.G.X.hom]
    (T : AdelicTwist F X.G) (K : AdelicLevels F X.G), X.TestChart T K →
    (∀ z : X.D.X, X.D.χ z = 1) ∧
    ∃ e : X.D.space ≃ T.Test, (∀ f, (e f).val = f.val) ∧
      ∀ f, ∀ᶠ V : Finset (FinitePlace F) in atTop,
        X.V ⊆ V ∧ f.val ∈ X.Level V ∧ IsUnitOff K.L V (e f).val

end Langlands.Stabilization.Global
