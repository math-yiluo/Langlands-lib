import Langlands.AlgebraicGeometry.Picard.FiniteWeilBaseChange
import Langlands.AbelianScheme.KernelTranslationSectionFormula

/-! # Evaluation of the finite Weil pairing by point comparison -/

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory
open scoped CategoryTheory.MonObj

namespace Langlands.AbelianScheme

open Langlands.AlgebraicGeometry.Picard Langlands.Scheme.Modules Langlands.SchemeModule
open Langlands.GroupScheme

set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option quotPrecheck false

variable (preservation : pullbackTensorComparisonIsIsoStatement.{u})
  (composition : PullbackTensorCompositionStatement.{u})
  (unitCoherence : PullbackTensorUnitCoherenceStatement.{u})
  (associativity : ExplicitPullbackTensorAssociativityStatement.{u})
  (comparison : TensorMonoidalLeftUnitorComparisonStatement.{u})
  (symmetry : PullbackTensorSymmetryStatement.{u})
  (stability : PicardZeroPullbackStatement.{u})
  {S : Scheme.{u}} [QuasiSeparatedSpace S] (A : AbelianScheme S)
  (hA : HasDualScheme A)
  (MA : LineBundle ((relativeSpace A.X.hom).obj (dualScheme A hA)))
  (evaluationA : tensorObj (poincareFamily A hA).obj.carrier MA.obj ≅
    structureSheaf ((relativeSpace A.X.hom).obj (dualScheme A hA)))

local notation "GA" => dualCommGroupSchemeFromEvaluation A hA preservation MA evaluationA
  stability composition unitCoherence associativity comparison symmetry
local notation "f" n:arg => multiplication A (n : ℤ)
local notation "primal" n:arg => kernelCommGroupScheme (f n)
local notation "dual" n:arg => torsion (GA).toGrp (n : ℤ)
local notation "ix" n:arg => (GroupScheme.kernelι (groupHom (f n))).hom.hom
local notation "iy" n:arg => (GroupScheme.torsionι (GA).toGrp (n : ℤ)).hom.hom

/-- The unit of the finite Weil pairing is the comparison of the two evaluations of
any trivialization of the `[n]`-pullback of the dual point's line bundle. -/
theorem finiteWeilValue_unit_eq_pointComparison (n : ℕ) {T : Over S}
    (x : T ⟶ (primal n).X) (y : T ⟶ (dual n).X)
    (α : (Scheme.Modules.pullback ((homFamilySpaceMap (f n)).app T)).obj
        (dualPointFamily A hA (y ≫ iy n)).obj.carrier ≅
      structureModule ((relativeSpace A.X.hom).obj T)) :
    Gm.pointsEquiv S T (finiteWeilValue preservation composition unitCoherence associativity
        comparison symmetry stability hA MA evaluationA n x y ≫ (mu.incl S n).toMul.hom.hom) =
      structureAutScalar (equalCompositeUnitAut ((homFamilySpaceMap (f n)).app T)
        (familyPoint (𝟙 T) (1 : T ⟶ A.X)) (familyPoint (𝟙 T) (x ≫ ix n))
        (familyPoint_kernel_homFamilySpaceMap (f n) (𝟙 T) x) α) := by
  rw [finiteWeilValue_incl,
    dualTorsionCharacter_eq_dualKernelCharacter A preservation composition unitCoherence
      associativity comparison symmetry stability hA MA evaluationA n y
      (torsion_dualSchemeMap_eq_origin A preservation composition unitCoherence associativity
        comparison symmetry stability hA MA evaluationA n y),
    dualKernelCharacter_eq_intrinsic hA stability (f n) hA _ _ α,
    ← Cartier.characterEvaluation_section, characterHomEquiv_intrinsicKernelCharacter,
    intrinsicKernelCharacterHom_points]
  have hb : baseChangePointsEquiv T.hom (primal n).toGrp
      (Over.mk (𝟙 T.left)) ((Cartier.sectionPointsEquiv (primal n) T).symm x) =
        (Cartier.sectionBaseIso T).hom ≫ x := by
    rw [← Iso.inv_comp_eq]
    exact (Cartier.sectionPointsEquiv (primal n) T).apply_symm_apply x
  have hp : kernelCharacterParameter (T := T) (Over.mk (𝟙 T.left)) =
      (Cartier.sectionBaseIso T).hom ≫ 𝟙 T := by
    ext
    simp [kernelCharacterParameter, Cartier.sectionBaseIso]
  rw [hb, hp, kernelTranslationUnit_precomp,
    kernelTranslationUnit_eq_point_comparison (f n) α (universalGlobalFunctions A)]
  rfl

end Langlands.AbelianScheme
