import Langlands.Shimura.PEL.HarrisWeilRawOrbits
import Langlands.AlgebraicGeometry.FiniteEtale.DiscreteActionEtaleGluing

/-! # Geometric evaluation in the realization of Harris Weil orbits -/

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

local notation "H" => ScalarExtensionSimilitudes A A (Global.FiniteAdeles ℚ) (D.harrisHodgePELForm C)
local notation "level" U:max => ((hodgeLevelFunctor D C).obj U).toSubgroup
local notation "fib" a:max => fiberFunctor (HarrisGeometricPoint.hom a) (HarrisGeometricPoint.finiteFibers a)
local notation "π" a:max => FundamentalGroup (HarrisGeometricPoint.hom a) (HarrisGeometricPoint.finiteFibers a)

variable {S : AdmissibleCMBaseCategory D C P.preservation P.composition P.unitCoherence
    P.associativity P.comparison P.symmetry P.stability P.square P.universality}
  (X : PositivePolarizedAction D C P.preservation P.composition P.unitCoherence
    P.associativity P.comparison P.symmetry P.stability P.square P.universality (S := S.obj.left))
  (U : HarrisLevel D)

local notation "Frame" a:max => letI := auxiliaryStarRing D C
  Tate.WeilAdelicFrame P.preservation P.composition P.unitCoherence P.associativity P.comparison
    P.symmetry P.stability X.hasDual X.geometry X.inversePoincare X.evaluation compatibility
    X.polarization h X.actionObj.action A (D.harrisHodgePELForm C) (HarrisGeometricPoint.hom a)
local notation "rightAction" a:max => letI := auxiliaryStarRing D C
  Tate.weilAdelicFrameRightAction P.preservation P.composition P.unitCoherence P.associativity P.comparison
    P.symmetry P.stability X.hasDual X.geometry X.inversePoincare X.evaluation compatibility
    X.polarization h X.actionObj.action A (D.harrisHodgePELForm C) (HarrisGeometricPoint.hom a)
local notation "Raw" => HarrisWeilRawOrbit D C P compatibility h (S := S) X U
local notation "monodromy" => harrisWeilRawOrbitMonodromy D C P compatibility h htor (S := S) X U
local notation "orbitPath" => harrisWeilRawOrbitPath D C P compatibility h htor (S := S) X U
local notation "orbitPath_trans" => harrisWeilRawOrbitPath_trans D C P compatibility h htor (S := S) X U
local notation "orbitPath_aut" => harrisWeilRawOrbitPath_aut D C P compatibility h htor (S := S) X U
local notation "orbitPath_symm" => harrisWeilRawOrbitPath_symm D C P compatibility h htor (S := S) X U

/-- Path transport intertwines raw orbit monodromy by conjugation. -/
theorem harrisWeilRawOrbitPath_monodromy {a b : HarrisGeometricPoint S.obj.left}
    (p : fib a ≅ fib b) (g : π a) (y : Raw a) :
    let := monodromy a
    let := monodromy b
    orbitPath p (g • y) = Aut.autMulEquivOfIso p g • orbitPath p y := by
  let := auxiliaryStarRing D C
  let : MulAction Hᵐᵒᵖ (Frame b) := rightAction b
  obtain ⟨eta, rfl⟩ := Quotient.exists_rep y
  exact congrArg (RightOrbit.mk (level U))
    (Tate.weilAdelicFrameTransport_monodromy P.preservation P.composition P.unitCoherence
      P.associativity P.comparison P.symmetry P.stability compatibility rationalWeilGeometricTransport
      X.hasDual X.geometry X.inversePoincare X.evaluation X.polarization h X.actionObj.action A
      (D.harrisHodgePELForm C) htor S.property.torsionUnits p g eta)

variable {s : HarrisGeometricPoint S.obj.left}

local notation "Realization" => letI := monodromy s
  DiscreteActionRealization s.hom s.finiteFibers (Raw s)

set_option maxHeartbeats 2400000 in
private theorem rawPointValue_changePath (Q : Realization)
    {t : HarrisGeometricPoint S.obj.left} (p q : fib s ≅ fib t)
    (u : letI := monodromy s; Over.mk t.hom ⟶ Q.over) :
    let := monodromy s
    orbitPath p (Q.pointEquiv p u) = orbitPath q (Q.pointEquiv q u) := by
  let : MulAction (π s) (Raw s) := monodromy s
  let : ConnectedSpace (Spec (.of t.Ω)) := inferInstanceAs (ConnectedSpace (PrimeSpectrum t.Ω))
  obtain ⟨⟨j, x⟩, rfl⟩ := (Q.homSumEquiv t.hom).symm.surjective u
  let g : π s := Aut.of (p ≪≫ q.symm)
  have hval : Q.pointEquiv q (Q.joinHom j x) = g • Q.pointEquiv p (Q.joinHom j x) := by
    rw [Q.pointEquiv_joinHom, Q.pointEquiv_joinHom, ← Q.fiberEquiv_smul]
    let Y := Q.coverAt j
    apply congrArg (fun y : Fiber s.hom Y => Q.fiberEquiv ⟨j, y⟩)
    change q.inv.app Y x = q.inv.app Y (p.hom.app Y (p.inv.app Y x))
    have hx := ConcreteCategory.congr_hom (p.inv_hom_id_app Y) x
    change p.hom.app Y (p.inv.app Y x) = x at hx
    exact congrArg (fun v : Fiber t.hom Y => q.inv.app Y v) hx.symm
  have hpath : g.asIso ≪≫ q = p := by
    change (p ≪≫ q.symm) ≪≫ q = p
    simp
  let y := Q.pointEquiv p (Q.joinHom j x)
  calc
    orbitPath p y = orbitPath (g.asIso ≪≫ q) y := congrArg (fun r => orbitPath r y) hpath.symm
    _ = orbitPath q (orbitPath g.asIso y) := orbitPath_trans g.asIso q y
    _ = orbitPath q (g • y) := congrArg (orbitPath q) (orbitPath_aut g y)
    _ = _ := congrArg (orbitPath q) hval.symm

/-- Geometric points of the realizing scheme are equivalent to actual raw
Weil orbits at their geometric base point. -/
def harrisWeilRawOrbitPointEquiv (Q : Realization) (t : HarrisGeometricPoint S.obj.left) :
    letI := monodromy s
    (Over.mk t.hom ⟶ Q.over) ≃ Raw t :=
  letI := monodromy s
  let p := Classical.choice (geometricPathExists s.hom t.hom s.finiteFibers t.finiteFibers)
  (Q.pointEquiv p).trans (orbitPath p)

local notation "pointOrbit" => harrisWeilRawOrbitPointEquiv D C P compatibility h htor (S := S) X U

/-- Geometric evaluation can be computed using any path from the reference point. -/
theorem harrisWeilRawOrbitPointEquiv_apply (Q : Realization)
    {t : HarrisGeometricPoint S.obj.left} (p : fib s ≅ fib t) (u : letI := monodromy s; Over.mk t.hom ⟶ Q.over) :
    let := monodromy s
    pointOrbit Q t u = orbitPath p (Q.pointEquiv p u) :=
  rawPointValue_changePath D C P compatibility h htor X U Q _ p u

section Tests

variable {T : Scheme.{0}} [ConnectedSpace T] [IsLocallyNoetherian T]

local notation "baseMap" b:max a:max => (fundamentalGroupMap (b) (HarrisGeometricPoint.hom a)
  (HarrisGeometricPoint.hom ((a).comp (b))) rfl (HarrisGeometricPoint.finiteFibers a)
  (HarrisGeometricPoint.finiteFibers ((a).comp (b))))
local notation "FixedAt" b:max a:max => letI := monodromy ((a).comp (b))
  {y : Raw ((a).comp (b)) // ∀ g : π a, (baseMap b a) g • y = y}

/-- A raw orbit fixed by the test group gives a map of the connected test
into the realizing scheme. -/
def harrisWeilRawOrbitTestHom (Q : Realization) (b : T ⟶ S.obj.left) (a : HarrisGeometricPoint T)
    (p : fib s ≅ fib (a.comp b)) (y : FixedAt b a) :
    let := monodromy s
    Over.mk b ⟶ Q.over := by
  let := monodromy s
  let := monodromy (a.comp b)
  have hy (g : π a) : Aut.autMulEquivOfIso p.symm ((baseMap b a) g) • orbitPath p.symm y.val =
      orbitPath p.symm y.val :=
    (harrisWeilRawOrbitPath_monodromy D C P compatibility h htor X U p.symm
      ((baseMap b a) g) y.val).symm.trans (congrArg (orbitPath p.symm) (y.property g))
  exact (Q.testHomEquiv b a.hom rfl a.finiteFibers p).symm ⟨orbitPath p.symm y.val, hy⟩

local notation "testLift" => harrisWeilRawOrbitTestHom D C P compatibility h htor (S := S) X U

/-- Geometric evaluation of the test map is the test's specified orbit
transported to the given point and then viewed on the base. -/
theorem harrisWeilRawOrbitTestHom_eval (Q : Realization) (b : T ⟶ S.obj.left)
    (a : HarrisGeometricPoint T) (p : fib s ≅ fib (a.comp b)) (y : FixedAt b a)
    {z : HarrisGeometricPoint T} (q : fib a ≅ fib z) :
    let := monodromy s
    pointOrbit Q (z.comp b) ((Over.homMk (U := Over.mk (z.comp b).hom)
      (V := Over.mk b) z.hom rfl) ≫ testLift Q b a p y) =
        orbitPath (pathPushforward b (a.comp b).finiteFibers (z.comp b).finiteFibers q) y.val := by
  let := monodromy s
  let e := pathPushforward b (a.comp b).finiteFibers (z.comp b).finiteFibers q
  let k := testLift Q b a p y
  have h₀ : Q.testValue b a.hom rfl p k = orbitPath p.symm y.val := by
    rw [← Q.testHomEquiv_val b a.hom rfl a.finiteFibers p k]
    change (Q.testHomEquiv b a.hom rfl a.finiteFibers p
      ((Q.testHomEquiv b a.hom rfl a.finiteFibers p).symm _)).val = _
    rw [Equiv.apply_symm_apply]
  have h₁ := Q.testValue_pathPushforward b a.hom z.hom (a.comp b).finiteFibers
    (z.comp b).finiteFibers p q k
  have hinv : orbitPath p (orbitPath p.symm y.val) = y.val := by
    rw [← orbitPath_symm p, Equiv.apply_symm_apply]
  calc
    _ = orbitPath (p ≪≫ e) (Q.testValue b z.hom rfl (p ≪≫ e) k) :=
      harrisWeilRawOrbitPointEquiv_apply D C P compatibility h htor X U Q (p ≪≫ e) _
    _ = orbitPath (p ≪≫ e) (orbitPath p.symm y.val) :=
      congrArg (orbitPath (p ≪≫ e)) (h₁.trans h₀)
    _ = orbitPath e (orbitPath p (orbitPath p.symm y.val)) := orbitPath_trans p e _
    _ = _ := congrArg (orbitPath e) hinv

end Tests

end Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel
