import Langlands.Shimura.PEL.HarrisWeilRawOrbitTests
import Langlands.AbelianScheme.Tate.ChartComparison

/-! # Comparing Harris Weil orbit representatives -/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped CategoryTheory.MonObj TensorProduct

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option quotPrecheck false

namespace Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel

open NumberField _root_.Algebra Langlands.AbelianScheme HarrisPolarizedWeilLevel
open Langlands.AbelianScheme.PolarizedFiniteLevel
open Langlands.AlgebraicGeometry.Picard Langlands.Scheme.Modules Langlands.SchemeModule
open Langlands.AlgebraicGeometry.FiniteEtale Langlands.GroupScheme
open GroupScheme.Tate (Index)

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
  (P : Prerequisites.{0})
  (compatibility : RelativeFiniteWeilTransitionStatement.{0})
  (h : Global.RationalProfiniteIntegerAdeleComparison)
  (htor : TorsionFiniteEtaleStatement.{0})

local notation "Bases" => AdmissibleCMBaseCategory D C P.preservation P.composition
  P.unitCoherence P.associativity P.comparison P.symmetry P.stability P.square P.universality
local notation "PObj" Z:max => PositivePolarizedAction D C P.preservation P.composition
  P.unitCoherence P.associativity P.comparison P.symmetry P.stability P.square P.universality (S := Z)
local notation "H" => ScalarExtensionSimilitudes A A (Global.FiniteAdeles ℚ) (D.harrisHodgePELForm C)
local notation "level" U:max => (hodgeLevelFunctor D C).obj U
local notation "Sub" U:max => ((hodgeLevelFunctor D C).obj U).toSubgroup
local notation "ab" X:max => letI := auxiliaryStarRing D C; (X).actionObj.abelianScheme
local notation "act" X:max => letI := auxiliaryStarRing D C; (X).actionObj
local notation "Raw" => HarrisWeilRawOrbit D C P compatibility h

variable {Z : AdmissibleCMBaseCategory D C P.preservation P.composition P.unitCoherence
    P.associativity P.comparison P.symmetry P.stability P.square P.universality}

/-- The actual Weil-compatible frame underlying a Harris orbit representative. -/
abbrev HarrisWeilFrame (X : PObj Z.obj.left) (a : HarrisGeometricPoint Z.obj.left) : Type :=
  letI := auxiliaryStarRing D C
  Tate.WeilAdelicFrame P.preservation P.composition P.unitCoherence P.associativity P.comparison
    P.symmetry P.stability X.hasDual X.geometry X.inversePoincare X.evaluation compatibility
    X.polarization h X.actionObj.action A (D.harrisHodgePELForm C) a.hom

local notation "WFrame" => HarrisWeilFrame D C P compatibility h (Z := Z)
local notation "rightAction" X:max a:max => letI := auxiliaryStarRing D C
  Tate.weilAdelicFrameRightAction P.preservation P.composition P.unitCoherence P.associativity P.comparison
    P.symmetry P.stability (X).hasDual (X).geometry (X).inversePoincare (X).evaluation compatibility
    (X).polarization (h) (X).actionObj.action A (D.harrisHodgePELForm C) (HarrisGeometricPoint.hom a)

/-- Pass from a compatible Weil frame to its right level orbit. -/
def harrisWeilFrameOrbitMk (X : PObj Z.obj.left) (U : HarrisLevel D)
    (a : HarrisGeometricPoint Z.obj.left) (eta : WFrame X a) : Raw X U a :=
  letI : MulAction Hᵐᵒᵖ (WFrame X a) := rightAction X a
  RightOrbit.mk (Sub U) eta

local notation "mkOrbit" => harrisWeilFrameOrbitMk D C P compatibility h (Z := Z)
local notation "Level" a:max U:max X:max => letI := auxiliaryStarRing D C
  (PolarizedWeilLevel.levelTower P.preservation P.composition P.unitCoherence P.associativity
    P.comparison P.symmetry P.stability P.square P.universality compatibility h A
    (D.harrisHodgePELForm C) (HarrisGeometricPoint.hom a) (HarrisGeometricPoint.finiteFibers a)
    htor Z.property.torsionUnits X).obj (level U)
local notation "multiple" => PolarizedWeilLevel.Multiple P.preservation P.composition P.unitCoherence
  P.associativity P.comparison P.symmetry P.stability P.square P.universality Z.property.pairAdditivity
local notation "isoAt" a:max => PolarizedWeilLevel.levelIso P.preservation P.composition P.unitCoherence
  P.associativity P.comparison P.symmetry P.stability P.square P.universality compatibility h A
  (D.harrisHodgePELForm C) (HarrisGeometricPoint.hom a) (HarrisGeometricPoint.finiteFibers a)
  htor Z.property.torsionUnits Z.property.pairAdditivity

section Isogeny

variable (X Y : PositivePolarizedAction D C P.preservation P.composition P.unitCoherence
    P.associativity P.comparison P.symmetry P.stability P.square P.universality (S := Z.obj.left))
  (a : HarrisGeometricPoint Z.obj.left) (q : ℚˣ)

local notation "frameMap" => Tate.weilAdelicFrameIsogeny P.preservation P.composition P.unitCoherence
  P.associativity P.comparison P.symmetry P.stability X.hasDual Y.hasDual X.geometry Y.geometry
  X.inversePoincare X.evaluation Y.inversePoincare Y.evaluation (Z.property.pairAdditivity X Y)
  X.polarization Y.polarization compatibility rationalWeilFunctoriality h
  X.actionObj.action Y.actionObj.action A (D.harrisHodgePELForm C) a.hom
local notation "frameMapRight" => Tate.weilAdelicFrameIsogeny_right P.preservation P.composition P.unitCoherence
  P.associativity P.comparison P.symmetry P.stability X.hasDual Y.hasDual X.geometry Y.geometry
  X.inversePoincare X.evaluation Y.inversePoincare Y.evaluation (Z.property.pairAdditivity X Y)
  X.polarization Y.polarization compatibility rationalWeilFunctoriality h
  X.actionObj.action Y.actionObj.action A (D.harrisHodgePELForm C) a.hom

/-- Apply the actual polarized isogeny to an orbit representative. -/
def harrisWeilFrameIsogeny (e : act X ≅ act Y)
    (he : letI := auxiliaryStarRing D C; multiple X Y q e) : WFrame X a ≃ WFrame Y a :=
  letI := auxiliaryStarRing D C
  frameMap q (RationalAlgebraAction.underlyingIso e) (RationalAlgebraAction.intertwines e.hom) he

local notation "isog" => harrisWeilFrameIsogeny D C P compatibility h (Z := Z)

/-- The isogeny sends each frame value by the underlying rational Tate map. -/
theorem harrisWeilFrameIsogeny_apply (e : act X ≅ act Y)
    (he : letI := auxiliaryStarRing D C; multiple X Y q e)
    (eta : WFrame X a) (x : (Global.FiniteAdeles ℚ) ⊗[ℚ] A) :
    letI := auxiliaryStarRing D C
    (isog X Y a q e he eta).val x = Tate.rationalHomMap (Over.mk a.hom) (fun _ => True)
      (RationalAlgebraAction.underlyingIso e).hom (eta.val x) := rfl

set_option maxHeartbeats 3600000 in
/-- Isogeny transport on invariant levels is represented by the image of
any frame representing the source level. -/
theorem harrisWeilLevelIso_raw_mk (U : HarrisLevel D) (e : act X ≅ act Y)
    (he : letI := auxiliaryStarRing D C; multiple X Y q e)
    (l : Level a U X) (eta : WFrame X a) (heta : l.val = mkOrbit X U a eta) :
    (letI := auxiliaryStarRing D C; (isoAt a) X Y (level U) q e he l).val =
      mkOrbit Y U a (isog X Y a q e he eta) := by
  let := auxiliaryStarRing D C
  let : MulAction Hᵐᵒᵖ (WFrame X a) := rightAction X a
  let : MulAction Hᵐᵒᵖ (WFrame Y a) := rightAction Y a
  let f := RightOrbit.map (Sub U) (isog X Y a q e he)
    (frameMapRight q (RationalAlgebraAction.underlyingIso e)
      (RationalAlgebraAction.intertwines e.hom) he)
  exact congrArg f heta

end Isogeny

section PointEquality

variable {Ω : Type} [Field Ω] [IsAlgClosed Ω]
  (X : PositivePolarizedAction D C P.preservation P.composition P.unitCoherence
    P.associativity P.comparison P.symmetry P.stability P.square P.universality (S := Z.obj.left))
  {a b : Spec (.of Ω) ⟶ Z.obj.left}

local notation "point" => HarrisGeometricPoint.mk Ω

/-- Reindex a Harris Weil frame along equality of the geometric point maps. -/
def harrisWeilFramePointEq (e : a = b) : WFrame X (point a) ≃ WFrame X (point b) := by
  subst b
  exact Equiv.refl _

/-- At each source vector, the equality comparison is the Tate test comparison. -/
theorem harrisWeilFramePointEq_apply (e : a = b) (eta : WFrame X (point a))
    (x : (Global.FiniteAdeles ℚ) ⊗[ℚ] A) :
    (harrisWeilFramePointEq D C P compatibility h X e eta).val x =
      Tate.rationalTestEq (ab X) (fun _ => True) e (eta.val x) := by
  subst b
  rfl

/-- Reindex a raw Harris orbit along equality of the geometric point maps. -/
def harrisWeilOrbitPointEq (U : HarrisLevel D) (e : a = b) :
    Raw X U (point a) ≃ Raw X U (point b) := by
  subst b
  exact Equiv.refl _

/-- The raw point comparison reindexes its frame representatives. -/
theorem harrisWeilOrbitPointEq_mk (U : HarrisLevel D) (e : a = b) (eta : WFrame X (point a)) :
    harrisWeilOrbitPointEq D C P compatibility h X U e (mkOrbit X U (point a) eta) =
      mkOrbit X U (point b) (harrisWeilFramePointEq D C P compatibility h X e eta) := by
  subst b
  rfl

variable (U : HarrisLevel D) {s : HarrisGeometricPoint Z.obj.left}

local notation "monodromy" => harrisWeilRawOrbitMonodromy D C P compatibility h htor (S := Z) X U s
local notation "Realization" => letI := monodromy
  DiscreteActionRealization s.hom s.finiteFibers (Raw X U s)
local notation "pointOrbit" => harrisWeilRawOrbitPointEquiv D C P compatibility h htor (S := Z) X U

/-- Two points over equal base morphisms agree when their represented orbits agree. -/
theorem harrisWeilRawOrbitPointEquiv_hom_eq (Q : Realization) (e : a = b)
    (l : letI := monodromy; Over.mk a ⟶ Q.over) (k : letI := monodromy; Over.mk b ⟶ Q.over)
    (he : harrisWeilOrbitPointEq D C P compatibility h X U e (pointOrbit Q (point a) l) =
      pointOrbit Q (point b) k) : l.left = k.left := by
  let := monodromy
  subst b
  exact congrArg (fun m : Over.mk a ⟶ Q.over => m.left) ((pointOrbit Q (point a)).injective he)

end PointEquality

end Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel
