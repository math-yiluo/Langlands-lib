import Langlands.Shimura.PEL.HarrisTaylorCMBettiComponentSections
import Langlands.Cohomology.ClopenPushforward
import Langlands.Cohomology.RightDerivedAdditive
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Products

/-! # Betti cohomology on the finite union of Harris components -/

noncomputable section

open CategoryTheory CategoryTheory.Limits TopologicalSpace Topology
open NumberField _root_.Algebra Langlands.Cohomology.TopologicalDerivedSections
open scoped Classical

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel

variable {E F A : Type}
  [Field E] [NumberField E] [IsTotallyReal E]
  [Field F] [NumberField F] [IsTotallyComplex F]
  [Algebra E F] [IsQuadraticExtension E F]
  [Ring A] [Algebra E A] [Algebra F A] [IsScalarTower E F A]
  [Algebra ℚ A] [IsScalarTower ℚ E A]
  {n : ℕ} (D : CentralSimpleUnitaryData E F A n)
  {L : Type} [Field L] [NumberField L] [IsCMField L]
  [IsQuadraticExtension ℚ L] [Algebra L F]
  {τ₀ : L →+* ℂ}
  (C : HarrisSignatureCharts D.toSecondKindInvolution n
    (harrisCMSection E (algebraMap L F) τ₀))
  [Module.Finite ℚ A]
  {K : Type} [Field K] [NumberField K]
  {W : Type} [AddCommGroup W] [Module K W]
  (ρ : (D.rationalInvolution.baseChange K).AlgebraicRepresentation W)
  (U : SmallCMLevel D)

variable (S : CMHarrisCompactComponents D C U)

omit [IsScalarTower E F A] in
/-- The component inclusion has closed image by the supplied disjoint-union homeomorphism. -/
theorem isClosed_range_cmHarrisComponentSummandChart (a : S.index) :
    IsClosed (Set.range (cmHarrisComponentSummandChart D C U S a)) :=
  (S.chart.isClosedEmbedding.comp IsClosedEmbedding.sigmaMk).isClosed_range

/-- Over the original coefficient field, ordinary Betti cohomology is the finite product
of the ordinary cohomology of the descended coefficient sheaves on the actual components. -/
def cmHarrisBettiComponentCohomologyIso (i : ℕ) :
    cmHarrisBettiCohomology D C ρ U i ≅ ModuleCat.of K (∀ a : S.index,
      (ordinaryCohomology (TopCat.of (CMHarrisComponentQuotient D C U
        (S.archimedean a) (S.finiteAdelic a))) K i).obj
        (cmHarrisComponentRationalSheaf D C ρ U (S.archimedean a) (S.finiteAdelic a))) := by
  letI : Finite S.index := S.finite_index
  let H := ordinaryCohomology (cmHarrisComplexPoints D C U) K i
  letI : H.Additive := Langlands.AlgebraicGeometry.Modules.CechResolution.rightDerived_additive _ _
  let T := cmHarrisComponentSheafOnLevel D C ρ U S
  let e (a : S.index) := (clopenPushforwardCohomologyIso (R := K)
    (cmHarrisComponentSummandChart D C U S a) (isOpenEmbedding_cmHarrisComponentSummandChart D C U S a)
    (isClosed_range_cmHarrisComponentSummandChart D C U S a) i).app
      (cmHarrisComponentRationalSheaf D C ρ U (S.archimedean a) (S.finiteAdelic a))
  exact H.mapIso (cmHarrisLocalSystemComponentIso D C ρ U S) ≪≫
    PreservesProduct.iso H T ≪≫ Pi.mapIso e ≪≫ ModuleCat.piIsoPi _

end Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel
