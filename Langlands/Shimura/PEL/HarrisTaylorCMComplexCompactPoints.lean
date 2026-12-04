import Langlands.Shimura.PEL.HarrisTaylorCMComplexPointBaseChange
import Langlands.Shimura.PEL.HarrisTaylorCMGeometricProjective
import Langlands.AlgebraicGeometry.PointTopology.HProjectivePointCompactness
import Langlands.AlgebraicGeometry.PointTopology.SchemeHausdorffProofs

/-! # Compact Hausdorff complex points of the Harris CM levels -/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite

set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true

namespace Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel

open NumberField _root_.Algebra Langlands.AbelianScheme HarrisPolarizedWeilLevel
open Langlands.AlgebraicGeometry.Picard Langlands.Scheme.Modules
open Langlands.Shimura.Coefficients Langlands.Cohomology Langlands.Geometry
open Langlands.AlgebraicGeometry.PointTopology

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

open Langlands.AlgebraicGeometry

variable (q : CMRepresentabilityStatement D C preservation composition unitCoherence
  associativity comparison symmetry stability square universality dualityNaturality
  polarizationStability compatibility h htor)

set_option hygiene false in
local notation "geometricOver" => cmGeometricOverTower D C preservation composition
  unitCoherence associativity comparison symmetry stability square universality
  dualityNaturality polarizationStability compatibility h htor q

variable [Module.Finite ℚ A]

variable (u : CMHarrisComplexUniformization D C preservation composition unitCoherence
  associativity comparison symmetry stability square universality dualityNaturality
  polarizationStability compatibility h htor q)

include u in
/-- The projective witness of the geometric level makes the uniformized Betti level
compact Hausdorff. The projection from the finite product is surjective because
there is a copy indexed by an element of `u.index`. -/
theorem CMHarrisComplexUniformization.compactHausdorff (U : SmallCMLevel D) :
    CompactSpace (cmHarrisComplexPoints D C U) ∧ T2Space (cmHarrisComplexPoints D C U) := by
  let : Algebra (AlgebraicClosure F) ℂ := u.embedding.toAlgebra
  let : TopologicalSpace (RingPoint (AlgebraicClosure F) ((geometricOver).obj U) ℂ) :=
    schemePointTopology (AlgebraicClosure F) ((geometricOver).obj U) ℂ
  let : TopologicalSpace u.index := ⊥
  let X := (geometricOver).obj U
  let e : RingPoint (AlgebraicClosure F) X ℂ ≃ₜ u.index × cmHarrisComplexPoints D C U :=
    u.homeomorph U
  have hp : Langlands.AlgebraicGeometry.IsHProjective X.hom := cmGeometricOverTower_projective D C preservation
    composition unitCoherence associativity comparison symmetry stability square universality
    dualityNaturality polarizationStability compatibility h htor q U
  let : CompactSpace (RingPoint (AlgebraicClosure F) X ℂ) :=
    compactSpace_schemePointTopology_of_isHProjective (AlgebraicClosure F) ℂ X hp
  let : IsProper X.hom := hp.isProper
  let : T2Space (RingPoint (AlgebraicClosure F) X ℂ) :=
    t2Space_schemePointTopology (AlgebraicClosure F) ℂ X
  let a := Classical.choice u.nonempty_index
  constructor
  · have hs : Function.Surjective (fun z => (e z).2) := fun x =>
      ⟨e.symm (a, x), congrArg Prod.snd (e.apply_symm_apply (a, x))⟩
    exact Function.Surjective.compactSpace (f := fun z => (e z).2)
      (continuous_snd.comp e.continuous) hs
  · apply T2Space.of_injective_continuous (f := fun x => e.symm (a, x))
    · intro x y he
      exact congrArg Prod.snd (e.symm.injective he)
    · exact e.symm.continuous.comp (continuous_const.prodMk continuous_id)

end Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel
