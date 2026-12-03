import Langlands.Shimura.PEL.HarrisTaylorCMComplexModuliPoints
import Langlands.Shimura.PEL.HarrisTaylorCMFieldClasses

/-! # Pointed Harris CM classes of actual complex points -/

noncomputable section

open CategoryTheory AlgebraicGeometry

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

namespace Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel

open NumberField _root_.Algebra Langlands.AbelianScheme
open Langlands.AlgebraicGeometry.Picard Langlands.Scheme.Modules

variable {E F A : Type}
  [Field E] [NumberField E] [IsTotallyReal E]
  [Field F] [NumberField F] [IsTotallyComplex F] [IsCMField F]
  [Algebra E F] [IsQuadraticExtension E F]
  [Ring A] [Algebra E A] [Algebra F A] [IsScalarTower E F A]
  [Algebra ℚ A] [IsScalarTower ℚ E A] [IsScalarTower ℚ F A]
  {n : ℕ} (D : CentralSimpleUnitaryData E F A n)
  {L : Type} [Field L] [NumberField L] [IsCMField L]
  [IsQuadraticExtension ℚ L] [Algebra L F]
  {τ₀ : L →+* ℂ}
  (C : HarrisSignatureCharts D.toSecondKindInvolution n
    (harrisCMSection E (algebraMap L F) τ₀))
  (preservation : pullbackTensorComparisonIsIsoStatement.{0})
  (composition : PullbackTensorCompositionStatement.{0})
  (unitCoherence : PullbackTensorUnitCoherenceStatement.{0})
  (associativity : ExplicitPullbackTensorAssociativityStatement.{0})
  (comparison : TensorMonoidalLeftUnitorComparisonStatement.{0})
  (symmetry : PullbackTensorSymmetryStatement.{0})
  (stability : PicardZeroPullbackStatement.{0})
  (square : MumfordBundlePicardZeroStatement.{0})
  (universality : PicardZeroUniversalBaseChangeStatement.{0})
  (dualityNaturality : DualAbelianBaseChangeNaturalityStatement.{0})
  (polarizationStability : PolarizationBaseChangeStatement.{0})
  (compatibility : RelativeFiniteWeilTransitionStatement.{0})
  (h : Global.RationalProfiniteIntegerAdeleComparison)
  (htor : TorsionFiniteEtaleStatement.{0})
  (q : CMRepresentabilityStatement D C preservation composition unitCoherence
    associativity comparison symmetry stability square universality dualityNaturality
    polarizationStability compatibility h htor)
  (φ : AlgebraicClosure F →+* ℂ)

local notation "β" => Spec.map (CommRingCat.ofHom (φ.comp (algebraMap F (AlgebraicClosure F))))
local notation "classes" => cmFieldIdentityClassTower D C preservation composition unitCoherence
  associativity comparison symmetry stability square universality β compatibility h htor
local notation "fieldIso" => cmFieldTestClassTowerIso D C preservation composition unitCoherence
  associativity comparison symmetry stability square universality β dualityNaturality
  polarizationStability compatibility h htor
local notation "points" => cmHarrisSchemeComplexPoints D C preservation composition unitCoherence
  associativity comparison symmetry stability square universality dualityNaturality
  polarizationStability compatibility h htor q φ
local notation "pointMap" => cmHarrisSchemeComplexMap D C preservation composition unitCoherence
  associativity comparison symmetry stability square universality dualityNaturality
  polarizationStability compatibility h htor q φ
local notation "moduliEquiv" => cmHarrisComplexModuliEquiv D C preservation composition
  unitCoherence associativity comparison symmetry stability square universality
  dualityNaturality polarizationStability compatibility h htor q φ

/-- Actual geometric complex points are the pointed numerical Weil-level classes
at the identity of `Spec ℂ`. -/
def cmHarrisComplexPointedClassEquiv (V : SmallCMLevel D) :
    points V ≃ (classes).obj V.obj :=
  (moduliEquiv V).trans (((fieldIso).app V.obj).toEquiv)

/-- The point equivalence commutes with the original level and Hecke maps. -/
theorem cmHarrisComplexPointedClassEquiv_map {V V' : SmallCMLevel D}
    (f : V ⟶ V') (p : points V) :
    cmHarrisComplexPointedClassEquiv D C preservation composition unitCoherence associativity
      comparison symmetry stability square universality dualityNaturality polarizationStability
      compatibility h htor q φ V' (pointMap f p) =
    (classes).map f.hom (cmHarrisComplexPointedClassEquiv D C preservation composition
      unitCoherence associativity comparison symmetry stability square universality
      dualityNaturality polarizationStability compatibility h htor q φ V p) := by
  change (fieldIso).hom.app V'.obj (moduliEquiv V' (pointMap f p)) =
    (classes).map f.hom ((fieldIso).hom.app V.obj (moduliEquiv V p))
  rw [cmHarrisComplexModuliEquiv_map]
  exact ConcreteCategory.congr_hom ((fieldIso).hom.naturality f.hom) (moduliEquiv V p)

end Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel
