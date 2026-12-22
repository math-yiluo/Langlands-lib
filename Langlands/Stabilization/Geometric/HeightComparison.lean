import Langlands.Stabilization.Geometric.ProjectedHeight
import Langlands.Stabilization.Geometric.HeightDomain
import Langlands.Stabilization.Geometric.KGroupCentreHeight
import Langlands.Global.AdelicLocalModularComparison
import Langlands.Global.Factors.HeckeEulerProduct
import Langlands.LocalField.PadicResidueNormalization

/-! # Compatibility of p-adic and adelic heights -/

noncomputable section
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry Langlands.GroupScheme Langlands.Global
open Langlands.Global.AdelicGroupPoints Langlands.Endoscopy
open Langlands.Global.AdelicFunctoriality
open scoped CategoryTheory.MonObj WithZero NNReal

universe u

namespace Langlands.Stabilization.Geometric

variable {F : Type u} [Field F] [NumberField F]
  {M : GroupScheme (Spec (CommRingCat.of F))}

omit [NumberField F] in
theorem characterUnits_baseChange {k : Type u} [Field k] [Algebra F k]
    (χ : rationalCharacters M)
    (x : rationalPoints ((GroupScheme.baseChange (algebraBaseMap F k)).obj M)) :
    characterUnits F M χ.toMul (CommAlgCat.of F k)
        (GaloisPointComparison.baseChangeCoeffEquiv F k M x) =
      rationalCharacterEval (rationalCharacters.baseChange (algebraBaseMap F k) χ) x := by
  apply Units.ext
  rw [rationalCharacterEval_val, rationalCharacters.characterEval_baseChange]
  rfl

variable (v : FinitePlace F)

local instance : ValuativeRel (FiniteCompletion F v) := (CompletionPadic.topologicalData v).valuativeRel
local instance : IsNonarchimedeanLocalField (FiniteCompletion F v) :=
  (CompletionPadic.topologicalData v).localField

private theorem completion_norm (x : (FiniteCompletion F v)ˣ) :
    ‖(x : FiniteCompletion F v)‖ =
      LocalField.residueNormalizedAbsoluteValue (FiniteCompletion F v) (x : FiniteCompletion F v) := by
  have hv : (Valued.v : Valuation (FiniteCompletion F v) ℤᵐ⁰) x.val ≠ 0 :=
    (map_ne_zero _).mpr x.ne_zero
  refine Eq.trans ?_
    ((CompletionPadic.topologicalData v).residueNormalizedAbsoluteValue_eq_normalizedAbs x.val).symm
  rw [NumberField.FinitePlace.norm_def,
    (CompletionPadic.topologicalData v).normalizedAbs_of_ne_zero x.ne_zero,
    HeckeEulerProduct.residueCardinality_eq,
    PadicField.TopologicalData.ord, FiniteExtension.topologicalData_discreteValuation,
    neg_neg, WithZeroMulInt.toNNReal_neg_apply _ hv]
  norm_cast

local notation "bv" => (algebraBaseMap F (FiniteCompletion F v))
local notation "Mv" => (Functor.obj (GroupScheme.baseChange bv) M)

/-- Map from actual points after base change to the global height space. -/
def finiteHeight (N : GroupScheme (Spec (CommRingCat.of F))) :
    rationalPoints ((GroupScheme.baseChange bv).obj N) → RealCharacterDual F N :=
  projectedDual bv LinearMap.id ∘ padicHeight ((GroupScheme.baseChange bv).obj N)

theorem finiteHeight_eq_characterLog [IsAffine M.X.left] (x : rationalPoints Mv) :
    finiteHeight v M x = characterLog F M (ofPlace F M (.inr v)
      (GaloisPointComparison.baseChangeCoeffEquiv F (FiniteCompletion F v) M x)) := by
  apply DFunLike.ext
  intro χ
  erw [characterLog_apply, characterNorm_ofPlace]
  change (localHeight Mv x).toAdd (rationalCharacters.baseChange bv χ) =
    Real.log ‖((characterUnits F M χ.toMul (CommAlgCat.of F (FiniteCompletion F v))
      (GaloisPointComparison.baseChangeCoeffEquiv F (FiniteCompletion F v) M x)).val)‖
  rw [characterUnits_baseChange, completion_norm, ← exp_localHeight, Real.log_exp]

theorem GlobalKGroup.localHeight_eq_finiteHeight (G : GlobalKGroup F) (i : G.Index)
    (x : ((G.localGroup (.inr v)).component ((G.localization (.inr v)).index i)).points) :
    (G.localHeight i (.inr v) x).toAdd = finiteHeight v (G.component i).G
      (rationalPoints.map ((G.localization (.inr v)).component i).iso.inv x) := by
  have := (G.component i).reductive.isAffineHom
  have := isAffine_of_isAffineHom (G.component i).G.X.hom
  erw [finiteHeight_eq_characterLog]
  let N := (G.component i).G
  let y := rationalPoints.map ((G.localization (.inr v)).component i).iso.inv x
  let z := GaloisPointComparison.baseChangeCoeffEquiv F (FiniteCompletion F v) N y
  change characterLog F N (ofPlace F N (.inr v)
    (N.affinePointMap (𝟙 (CommAlgCat.of F (FiniteCompletion F v))) z)) = _
  erw [affinePointMap_id]
  rfl

theorem GlobalKGroup.continuous_localHeight (G : GlobalKGroup F) (i : G.Index) (w : Place F) :
    letI := ((G.localGroup w).component ((G.localization w).index i)).pointTopology
    Continuous (fun y => (G.localHeight i w y).toAdd) := by
  let := ((G.localGroup w).component ((G.localization w).index i)).pointTopology
  have := (G.component i).reductive.isAffineHom
  have := isAffine_of_isAffineHom (G.component i).G.X.hom
  exact (continuous_characterLog F (G.component i).G).comp
    ((continuous_ofPlace F (G.component i).G w).comp
      ((G.localization w).component i).continuous_toPlacePoints)

theorem GlobalKGroup.height_eq_sumHeight (G : GlobalKGroup F) (V : Finset (Place F))
    (i : G.Index) (x : G.ComponentPoints V (G.indices V i)) :
    (G.height V i x).toAdd =
      sumHeight (M := fun w : V =>
        ((G.localGroup w.val).component ((G.localization w.val).index i)).points)
        (fun w y => (G.localHeight i w.val y).toAdd) x := by
  change (∏ w : V, G.localHeight i w.val (x w)).toAdd = _
  rw [toAdd_prod]
  rfl

end Langlands.Stabilization.Geometric
