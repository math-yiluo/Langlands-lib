import Langlands.Shimura.PEL.HarrisCMPrincipalFiniteActionChart
import Langlands.Shimura.PEL.HarrisCMOrdinaryMarkedActionBaseChange
import Langlands.Shimura.PEL.HarrisCubicGraphAffineChart
import Langlands.AbelianScheme.RelativeEndomorphismOpenCoverGluing

/-! # The finite marked Harris action scheme on an ordinary family -/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open scoped CategoryTheory.MonObj TensorProduct

set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option quotPrecheck false

namespace Langlands.AbelianScheme.PolarizedFiniteLevel

universe u

open Langlands.Shimura.PEL

variable {P : Prerequisites.{u}} {S : Scheme.{u}} [IsLocallyNoetherian S]
    {g d n : ℕ} (a : Datum P S g d n) (hd : 0 < d)

/-- The affine frames of the canonical cubic form a base open cover. -/
def Datum.affineCubicFrameCover : S.OpenCover where
  I₀ := a.AffineCubicFrame
  X i := Spec i.ring
  f i := i.toBase
  mem₀ := by
    rw [Scheme.presieve₀_mem_precoverage_iff]
    exact ⟨a.exists_affineCubicFrame_point hd, inferInstance⟩

/-- The relative endomorphism scheme on the actual affine cube chart,
with the labels from its canonical cubic embedding. -/
def Datum.cubicGraphEndomorphismPieces (i : a.AffineCubicFrame) :
    ProjectiveEndomorphismGraphPieces (a.pullback i.toBase).abelian
      (a.cubicGraphAffineChart hd i).module :=
  projectiveEndomorphismGraphPieces (a.pullback i.toBase).abelian
    (a.cubicGraphAffineChart hd i).module (a.cubicGraphAffineChart hd i).invertible
    (a.cubicGraphAffineChart hd i).embedding

/-- The global separated locally finite type relative endomorphism scheme of
the ordinary datum, obtained from the actual cubic chart representatives. -/
def Datum.cubicGraphEndomorphismRepresentation : GlobalRelativeEndomorphismRepresentation a.abelian :=
  globalRelativeEndomorphismRepresentation a.abelian (a.affineCubicFrameCover hd)
    (fun i => (a.cubicGraphEndomorphismPieces hd i).scheme)
    (fun i => (a.cubicGraphEndomorphismPieces hd i).comparisonAllTests)
    (fun i => (a.cubicGraphEndomorphismPieces hd i).locallyOfFiniteType)
    (fun i => (a.cubicGraphEndomorphismPieces hd i).separated)

end Langlands.AbelianScheme.PolarizedFiniteLevel

namespace Langlands.Shimura.PEL.HarrisPolarizedWeilLevel

open NumberField _root_.Algebra Langlands.AbelianScheme
open Langlands.AbelianScheme.PolarizedFiniteLevel
open Langlands.AlgebraicGeometry.Picard
open Langlands.GroupScheme.Tate (Index)

local notation "Tests" X:max => ObjectProperty.FullSubcategory
  (fun T : Over X => IsLocallyNoetherian T.left)
local notation "testPoints" X:max => (locallyNoetherianTestInclusion _).op ⋙ uliftYoneda.{0}.obj X

section Yoneda

variable {S S' : Scheme.{0}} (b : S' ⟶ S) (X : Over S)

private def testPointsBaseChangeIso :
    testPoints ((Over.pullback b).obj X) ≅
      (locallyNoetherianTestMap b).op ⋙ testPoints X :=
  NatIso.ofComponents
    (fun Q => (Equiv.ulift.trans
      (((Over.mapPullbackAdj b).homEquiv Q.unop.obj X).symm.trans
        Equiv.ulift.symm)).toIso)
    (by
      intro Q Q' f
      refine ConcreteCategory.hom_ext _ _ (fun q => ?_)
      exact congrArg ULift.up
        ((Over.mapPullbackAdj b).homEquiv_naturality_left_symm f.unop.hom q.down))

private def testYonedaIso (Q : Tests S) :
    uliftYoneda.{0}.obj Q ≅ testPoints Q.obj :=
  NatIso.ofComponents
    (fun V => (Equiv.ulift.trans
      ((ObjectProperty.fullyFaithfulι (fun T : Over S => IsLocallyNoetherian T.left)).homEquiv.trans
        Equiv.ulift.symm)).toIso)
    (by
      intro V W f
      refine ConcreteCategory.hom_ext _ _ (fun q => ?_)
      rfl)

private def isoOfTestPoints {Y : Over S}
    (hX : IsLocallyNoetherian X.left) (hY : IsLocallyNoetherian Y.left)
    (e : testPoints X ≅ testPoints Y) : X ≅ Y :=
  (locallyNoetherianTestInclusion S).mapIso
    ((ULiftYoneda.fullyFaithful (Tests S)).preimageIso
      (testYonedaIso ⟨X, hX⟩ ≪≫ e ≪≫ (testYonedaIso ⟨Y, hY⟩).symm))

end Yoneda

variable {E F A : Type}
    [Field E] [NumberField E] [IsTotallyReal E]
    [Field F] [NumberField F] [IsTotallyComplex F]
    [Algebra E F] [IsQuadraticExtension E F]
    [Ring A] [Algebra E A] [Algebra F A] [IsScalarTower E F A]
    [Algebra ℚ A] [IsScalarTower ℚ E A] [IsScalarTower ℚ F A] [IsScalarTower ℚ E F]
    {n : ℕ} (D : CentralSimpleUnitaryData E F A n)
    {L : Type} [Field L] [NumberField L] [IsCMField L]
    [IsQuadraticExtension ℚ L] [Algebra L F]
    {τ₀ : L →+* ℂ}
    (C : HarrisSignatureCharts D.toSecondKindInvolution n
      (harrisCMSection E (algebraMap L F) τ₀))
    (P : Prerequisites.{0}) (compatibility : RelativeFiniteWeilTransitionStatement.{0})
    (h : Global.RationalProfiniteIntegerAdeleComparison)
    {S : Scheme.{0}} [IsLocallyNoetherian S] (p : S ⟶ Spec (.of F))
    {d : ℕ} (m : Index (fun _ => True))
    (a : Datum P S (Module.finrank ℚ E * n ^ 2) d m.val)
    (dualityNaturality : DualAbelianBaseChangeNaturalityStatement.{0})

local notation "markedFunctor" => (harrisOrdinaryMarkedActionSubfunctor D C P p m a
  compatibility h dualityNaturality).toFunctor

/-- A finite over-base scheme representing the compatible marked Harris
actions on an ordinary polarized datum. -/
structure OrdinaryMarkedActionRepresentation where
  scheme : Over S
  finite : IsFinite scheme.hom
  represents : testPoints scheme ≅ markedFunctor

variable (htor : TorsionFiniteEtaleStatement.{0})
    (U : FiniteAdelicScalarExtensionLevel A A (D.harrisHodgePELForm C))
    (hU : U.toSubgroup = harrisIntegralAdeleCongruence D C m.val)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4500000 in
/-- The affine cubic constructions give a finite marked action scheme over the
entire ordinary base in the division case. -/
def ordinaryMarkedActionRepresentation
    (hd : 0 < d) (hD : D.IsDivision)
    (hDegree : HarrisPrimitiveOrdinaryDegreeUniform D C P compatibility h d) :
    OrdinaryMarkedActionRepresentation D C P compatibility h p m a dualityNaturality := by
  let Y := a.cubicGraphEndomorphismRepresentation hd
  let : LocallyOfFiniteType Y.scheme.hom := Y.locallyOfFiniteType
  let : IsSeparated Y.scheme.hom := Y.separated
  let e := Functor.isoWhiskerLeft (locallyNoetherianTestInclusion S).op Y.comparison
  let good := CompatibleMarkingLocus.compatibleMarkingLocus D C P compatibility h p m a
    Y.scheme e
  let X := CompatibleMarkingLocus.clopenChart D C P p m a Y.scheme e good
  let eX := CompatibleMarkingLocus.compatibleMarkingLocusIso D C P compatibility h p m a
    Y.scheme e dualityNaturality htor U hU
  refine ⟨X, ?_, eX⟩
  let cover := a.affineCubicFrameCover hd
  apply IsZariskiLocalAtTarget.of_openCover (P := @IsFinite) cover
  intro i
  let j := i.toBase
  let a' := a.pullback j
  let G := a.cubicGraphEndomorphismPieces hd i
  let Xi := PrincipalFiniteActionChart.markingChart D C P compatibility h (j ≫ p) m a' G
  let eXi := PrincipalFiniteActionChart.markingChartIso D C P compatibility h (j ≫ p) m a' G
    htor dualityNaturality U hU
  have hfin : IsFinite Xi.hom := PrincipalFiniteActionChart.isFinite_compatibleMarkingLocus
    D C P compatibility h (j ≫ p) m a' G htor dualityNaturality U hU
    (a.cubicGraphAffineChart hd i).isoCubic hD hd hDegree
  let X' := (Over.pullback j).obj X
  let e' : testPoints X' ≅ testPoints Xi :=
    testPointsBaseChangeIso j X ≪≫ Functor.isoWhiskerLeft (locallyNoetherianTestMap j).op eX ≪≫
      harrisOrdinaryMarkedActionBaseChangeIso D C P p j m a compatibility h dualityNaturality ≪≫
      eXi.symm
  let : LocallyOfFiniteType X.hom := inferInstanceAs
    (LocallyOfFiniteType (CompatibleMarkingLocus.clopenChart D C P p m a Y.scheme e good).hom)
  let : LocallyOfFiniteType X'.hom := MorphismProperty.pullback_snd (P := @LocallyOfFiniteType)
    X.hom j inferInstance
  let : IsFinite Xi.hom := hfin
  let iso := isoOfTestPoints X' (LocallyOfFiniteType.isLocallyNoetherian X'.hom)
    (LocallyOfFiniteType.isLocallyNoetherian Xi.hom) e'
  change IsFinite X'.hom
  rw [← Over.w iso.hom]
  exact (MorphismProperty.cancel_left_of_respectsIso (@IsFinite) iso.hom.left Xi.hom).mpr hfin

end Langlands.Shimura.PEL.HarrisPolarizedWeilLevel
