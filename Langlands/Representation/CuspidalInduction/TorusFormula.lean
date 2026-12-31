import Langlands.Representation.CuspidalInduction.UnramifiedTorus
import Langlands.Representation.CuspidalInduction.StrictThreshold
import Langlands.Geometry.Building.TorusFiltration.ConnectedNeronModel

/-! The common torus filtration of (2.1) with explicit connected
integral points and every splitting field in the separable closure. -/
noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj NNReal
namespace CuspidalInduction.OrdinaryDepth
open Langlands Langlands.GroupScheme Langlands.Geometry.Building
open Langlands.GroupScheme.GaloisPointComparison Langlands.LocalField
open Langlands.LocalGalois.Separable
universe u
set_option backward.isDefEq.respectTransparency false
variable (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F]
    (T : CommGroupScheme (Spec (CommRingCat.of (UnramifiedClosure F)))) [IsAffine T.X.left]
    (hT : IsTorus T.toGrp)
local notation "K" => UnramifiedClosure F
local notation "Ω" => SeparableClosure F

def TorusFormula : Prop :=
  let M := connectedNeronModel F T hT
  let W := localTorusFiltration F T hT
  M.IsSmooth ∧ M.HasGeometricallyConnectedFibres ∧
  M.integralPoints = W 0 ∧ Nonempty (LocalTorusSplittingData F T) ∧
  ∀ E : IntermediateField K Ω, IsSplitTorus (baseChanged K E T.toGrp) →
    ∀ t : rationalPoints T.toGrp, ∀ r : ℝ≥0,
      let test := fun (s : ℝ≥0) => ∀ χ : rationalCharacters (baseChanged K E T.toGrp),
        ((s : ℝ) : WithTop ℝ) ≤ algebraicExtensionAddValuation F Ω (algebraMap E Ω
          ((rationalCharacterEval χ (rationalExtend K E T.toGrp t) : E) - 1))
      (0 < r → (t ∈ W r ↔ t ∈ M.integralPoints ∧ test r)) ∧
      (t ∈ above W r ↔ t ∈ M.integralPoints ∧ ∃ s > r, test s)

theorem torus_formula : TorusFormula F T hT := by
  refine ⟨connectedNeronModel_isSmooth F T hT,
    connectedNeronModel_hasGeometricallyConnectedFibres F T hT,
    connectedNeronModel_integralPoints F T hT, ⟨localTorusSplittingData F T hT⟩,?_⟩
  intro E split t r
  dsimp only
  rw [connectedNeronModel_integralPoints]
  exact ⟨fun hr => torus_test F T hT E split hr t, torus_strict_test F T hT E split r t⟩

end CuspidalInduction.OrdinaryDepth
