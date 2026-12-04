import Langlands.Shimura.Unitary.PlaceTensorDecomposition
import Langlands.Shimura.Unitary.HarrisSplitPrimeFactorLevels
import Langlands.TraceFormula.DivisionLocalChartTopology

/-! # Topology of the completed tensor factors -/

noncomputable section

set_option autoImplicit false
set_option quotPrecheck false

open NumberField
open scoped NumberField TensorProduct Langlands.Global.AdelicFunctoriality.FiniteExtension

namespace Langlands.Shimura.PlaceTensor

open Langlands.Global Langlands.Global.AdelicFunctoriality

variable {E F A : Type} [Field E] [NumberField E] [Field F] [NumberField F]
  [Algebra E F] [FiniteDimensional E F] [Ring A] [Algebra E A] [Algebra F A]
  [IsScalarTower E F A] [FiniteDimensional F A] (v : Langlands.Global.FinitePlace E)

set_option hygiene false in
local notation "D[" w "]" => (Subtype.val w).adicCompletion F ⊗[F] A

private local instance : TopologicalSpace ((v.adicCompletion E) ⊗[E] A) := moduleTopology (v.adicCompletion E) ((v.adicCompletion E) ⊗[E] A)
private local instance : IsModuleTopology (v.adicCompletion E) ((v.adicCompletion E) ⊗[E] A) := ⟨rfl⟩
private local instance (w : (FinitePlacesAbove F v)) : TopologicalSpace D[w] := moduleTopology (w.val.adicCompletion F) D[w]
private local instance (w : (FinitePlacesAbove F v)) : IsModuleTopology (w.val.adicCompletion F) D[w] := ⟨rfl⟩

private def completionScalar (w : (FinitePlacesAbove F v)) : (v.adicCompletion E) →+* w.val.adicCompletion F :=
  letI : w.val.asIdeal.LiesOver v.asIdeal := w.2
  FiniteExtension.completionMap v w.val

omit [FiniteDimensional E F] in
private theorem continuous_completionScalar (w : (FinitePlacesAbove F v)) : Continuous (completionScalar v w) :=
  letI : w.val.asIdeal.LiesOver v.asIdeal := w.2
  FiniteExtension.continuous_completionMap v w.val

private local instance (w : (FinitePlacesAbove F v)) : Module (v.adicCompletion E) D[w] :=
  Module.compHom D[w] (completionScalar v w)

private def placeTensorLinearEquiv : ((v.adicCompletion E) ⊗[E] A) ≃ₗ[(v.adicCompletion E)] ((∀ w : (FinitePlacesAbove F v), D[w])) :=
  { (placeTensorEquiv v A).toAddEquiv with
    map_smul' := fun r x => by
      funext w
      let : w.val.asIdeal.LiesOver v.asIdeal := w.2
      induction x using TensorProduct.inductionOn with
      | add x y hx hy =>
        change placeTensorEquiv v A (r • x) w =
          completionScalar v w r • placeTensorEquiv v A x w at hx
        change placeTensorEquiv v A (r • y) w =
          completionScalar v w r • placeTensorEquiv v A y w at hy
        change placeTensorEquiv v A (r • (x + y)) w =
          completionScalar v w r • placeTensorEquiv v A (x + y) w
        rw [smul_add, map_add, map_add, Pi.add_apply, Pi.add_apply, hx, hy, smul_add]
      | tmul s b =>
        change placeTensorEquiv v A (r • (s ⊗ₜ[E] b)) w =
          completionScalar v w r • placeTensorEquiv v A (s ⊗ₜ[E] b) w
        rw [TensorProduct.smul_tmul', smul_eq_mul, placeTensorEquiv_tmul, placeTensorEquiv_tmul,
          map_mul, TensorProduct.smul_tmul', smul_eq_mul]
        rfl }

omit [FiniteDimensional E F] [Algebra E A] [IsScalarTower E F A] [FiniteDimensional F A] in
private theorem continuousSMul_factor (w : FinitePlacesAbove F v) :
    ContinuousSMul (v.adicCompletion E) D[w] := by
  have := ModuleTopology.continuousSMul (w.val.adicCompletion F) D[w]
  exact MulAction.continuousSMul_compHom (M := w.val.adicCompletion F) (X := D[w])
    (f := (completionScalar v w).toMonoidHom) (continuous_completionScalar v w)

/-- The completed tensor comparison with the product of the completions is a
homeomorphism for the module topologies. -/
def placeTensorHomeomorph : ((v.adicCompletion E) ⊗[E] A) ≃ₜ ((∀ w : (FinitePlacesAbove F v), D[w])) := by
  have : FiniteDimensional E A := FiniteDimensional.trans E F A
  have : ∀ w : (FinitePlacesAbove F v), IsTopologicalAddGroup D[w] :=
    fun w => IsModuleTopology.isTopologicalAddGroup (w.val.adicCompletion F) D[w]
  have : ∀ w : (FinitePlacesAbove F v), T2Space D[w] := fun w =>
    (AlgebraInvolution.coordinateEquiv (w.val.adicCompletion F)
      (Module.finBasis F A)).toHomeomorph.isEmbedding.t2Space
  have : FiniteDimensional (v.adicCompletion E) ((∀ w : (FinitePlacesAbove F v), D[w])) :=
    (placeTensorLinearEquiv (F := F) (A := A) v).finiteDimensional
  let : NontriviallyNormedField (v.adicCompletion E) :=
    Valued.toNontriviallyNormedField _ (WithZero (Multiplicative ℤ))
  have hpi : ContinuousSMul (v.adicCompletion E) (∀ w : FinitePlacesAbove F v, D[w]) := by
    have h := continuousSMul_factor (F := F) (A := A) v
    infer_instance
  exact @linearEquivHomeomorph _ _ _ _ _ _ _ _ _ _ _ _ _ hpi _ _
    (placeTensorLinearEquiv (F := F) (A := A) v)

@[simp] theorem placeTensorHomeomorph_apply (x : ((v.adicCompletion E) ⊗[E] A)) :
    placeTensorHomeomorph (F := F) (A := A) v x = placeTensorEquiv v A x := rfl

/-- The induced topological-group comparison of completed units. -/
def placeUnitsContinuousEquiv : ((v.adicCompletion E) ⊗[E] A)ˣ ≃ₜ* (∀ w : (FinitePlacesAbove F v), D[w]ˣ) where
  toMulEquiv := placeUnitsEquiv v A
  continuous_toFun := continuous_pi fun w => Units.continuous_iff.mpr
    ⟨((continuous_apply w).comp ((placeTensorHomeomorph (F := F) (A := A) v).continuous.comp
        Units.continuous_val)).congr fun _ => rfl,
      ((continuous_apply w).comp ((placeTensorHomeomorph (F := F) (A := A) v).continuous.comp
        Units.continuous_coe_inv)).congr fun _ => rfl⟩
  continuous_invFun := Units.continuous_iff.mpr
    ⟨((placeTensorHomeomorph (F := F) (A := A) v).symm.continuous.comp
        (continuous_pi fun w => Units.continuous_val.comp (continuous_apply w))).congr
          fun _ => rfl,
      ((placeTensorHomeomorph (F := F) (A := A) v).symm.continuous.comp
        (continuous_pi fun w => Units.continuous_coe_inv.comp (continuous_apply w))).congr
          fun x => by
            change _ = (((placeUnitsEquiv v A).symm x)⁻¹ : (v.adicCompletion E ⊗[E] A)ˣ).val
            rw [← map_inv]
            rfl⟩

end Langlands.Shimura.PlaceTensor
