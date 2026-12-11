import Langlands.AbelianScheme.Tate.PrimeAwaySplit
import Langlands.Shimura.PEL.HarrisTaylorCMPrimeMonodromyLevel

/-! # The adelic frame and the local Tate action -/

noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj TensorProduct

set_option autoImplicit false
set_option quotPrecheck false
set_option hygiene false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true

local instance (p : Nat.Primes) : Fact p.val.Prime := ⟨p.property⟩

namespace Langlands.AbelianScheme.Tate

open Langlands.Shimura.PEL

universe u v w

variable {S : Scheme.{u}} (B : AbelianScheme S)
  (h : Global.RationalProfiniteIntegerAdeleComparison)
  {D : Type v} [Ring D] [Algebra ℚ D]
  (i : D →ₐ[ℚ] Rationalization.End B)
  (V : Type w) [AddCommGroup V] [Module ℚ V] [Module D V] [IsScalarTower ℚ D V]
  {Ω : Type u} [Field Ω] (s : Spec (.of Ω) ⟶ S)

local notation "Af" => Global.FiniteAdeles ℚ

/-- Every vector in the rational Tate module at the chosen prime comes from
local coordinates in the adelic frame. -/
theorem localFrameToPrime_surjective (v : Global.FinitePlace ℚ) :
    letI := scalarExtensionAlgebraModule D V Af
    ∀ eta : AdelicFrame B h i (Af ⊗[ℚ] V) s,
      Function.Surjective (localFrameToPrime B h i V s v eta) := by
  let := scalarExtensionAlgebraModule D V Af
  intro eta z
  let p := (Rat.HeightOneSpectrum.primesEquiv v).val
  let split := GroupScheme.Tate.PrimeComparison.rationalPrimeAwayEquiv B.toGrp (Over.mk s) p
  let y := split.symm (z, 0)
  refine ⟨frameEvaluation V v (eta.symm y), ?_⟩
  rw [localFrameToPrime_evaluation, LinearEquiv.apply_symm_apply]
  exact congrArg Prod.fst (split.apply_symm_apply (z, 0))

/-- The prime component of an adelic frame, viewed as a rational linear
equivalence. -/
def localFrameToPrimeEquiv (v : Global.FinitePlace ℚ) :
    letI := scalarExtensionAlgebraModule D V Af
    AdelicFrame B h i (Af ⊗[ℚ] V) s →
      (Global.FiniteCompletion ℚ v ⊗[ℚ] V) ≃ₗ[ℚ]
        GroupScheme.Tate.PrimeAdic.Rational B.toGrp (Over.mk s)
          (Rat.HeightOneSpectrum.primesEquiv v).val := by
  let := scalarExtensionAlgebraModule D V Af
  intro eta
  exact LinearEquiv.ofBijective (localFrameToPrime B h i V s v eta)
    ⟨localFrameToPrime_injective B h i V s v eta, localFrameToPrime_surjective B h i V s v eta⟩

@[simp] theorem localFrameToPrimeEquiv_apply (v : Global.FinitePlace ℚ) :
    letI := scalarExtensionAlgebraModule D V Af
    ∀ (eta : AdelicFrame B h i (Af ⊗[ℚ] V) s) (x : Global.FiniteCompletion ℚ v ⊗[ℚ] V),
      localFrameToPrimeEquiv B h i V s v eta x = localFrameToPrime B h i V s v eta x := by
  let := scalarExtensionAlgebraModule D V Af
  intros
  rfl

end Langlands.AbelianScheme.Tate

namespace Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel

open NumberField _root_.Algebra Langlands.AbelianScheme HarrisPolarizedWeilLevel
open Langlands.AlgebraicGeometry.Picard Langlands.Scheme.Modules
open Langlands.AlgebraicGeometry.FiniteEtale Langlands.GroupScheme
open Langlands.AbelianScheme.Tate
open GroupScheme.Tate (Index)

variable {S : Scheme.{0}}
  {Ω : Type} [Field Ω] (s : Spec (.of Ω) ⟶ S)
  (hs : ∀ Y : Cover S, Finite (Fiber s Y))
  (htor : TorsionFiniteEtaleStatement.{0})
  (hu : ∀ k : Index (fun _ => True), IsUnit (k.val : Γ(S, ⊤)))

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
  (preservation : pullbackTensorComparisonIsIsoStatement.{0})
  (composition : PullbackTensorCompositionStatement.{0})
  (unitCoherence : PullbackTensorUnitCoherenceStatement.{0})
  (associativity : ExplicitPullbackTensorAssociativityStatement.{0})
  (comparison : TensorMonoidalLeftUnitorComparisonStatement.{0})
  (symmetry : PullbackTensorSymmetryStatement.{0})
  (stability : PicardZeroPullbackStatement.{0})
  (square : MumfordBundlePicardZeroStatement.{0})
  (universality : PicardZeroUniversalBaseChangeStatement.{0})
  (compatibility : RelativeFiniteWeilTransitionStatement.{0})
  (h : Global.RationalProfiniteIntegerAdeleComparison)
  [hμfin : ∀ k : Index (fun _ => True), IsFinite (mu S k.val).X.hom]
  [hμet : ∀ k : Index (fun _ => True), Etale (mu S k.val).X.hom]
  [QuasiSeparatedSpace S]
  (X : PositivePolarizedAction D C preservation composition unitCoherence
    associativity comparison symmetry stability square universality (S := S))

local notation "OriginalGroup" => D.rationalInvolution.FiniteAdelicPointsᵐᵒᵖ
local notation "SourceGroup" => ScalarExtensionSimilitudePoints A A
  (Global.FiniteAdeles ℚ) (D.harrisHodgePELForm C)
local notation "scalarEquiv" => D.harrisFiniteAdelicScalarExtensionContinuousEquiv
  (D.harrisHodgePELUnit C) (D.harrisHodgePELUnit_skew C)
local notation "Frame" => WeilAdelicFrame preservation composition unitCoherence
  associativity comparison symmetry stability X.hasDual X.geometry X.inversePoincare
  X.evaluation compatibility X.polarization h X.actionObj.action A (D.harrisHodgePELForm C) s
local notation "rightAction" => weilAdelicFrameRightAction preservation composition
  unitCoherence associativity comparison symmetry stability X.hasDual X.geometry
  X.inversePoincare X.evaluation compatibility X.polarization h X.actionObj.action
  A (D.harrisHodgePELForm C) s
local notation "leftAction" => weilAdelicFrameMonodromyAction preservation composition
  unitCoherence associativity comparison symmetry stability compatibility
  rationalWeilGeometricTransport X.hasDual X.geometry X.inversePoincare X.evaluation
  X.polarization h X.actionObj.action A (D.harrisHodgePELForm C) s hs htor hu
  (hμfin := hμfin) (hμet := hμet)
local notation "B" => X.actionObj.abelianScheme
local notation "fullMonodromy" => rationalMonodromyRepresentation s hs htor B (fun _ => True) hu
local notation "localFrame" v:max eta:max => localFrameToPrime B h X.actionObj.action A s v eta.1
local notation "localPoint" v:max u:max =>
  D.rationalInvolution.pointsMap (AlgebraInvolution.finiteEvaluation v) u

set_option maxHeartbeats 1500000 in
/-- The monodromy translate of the adelic frame identifies prime Tate
monodromy with right multiplication by the evaluated group element. -/
theorem cmHarrisPrimeTateFrame_action (v : Global.FinitePlace ℚ) :
    letI := auxiliaryStarRing D C
    letI : MulAction SourceGroupᵐᵒᵖ Frame := rightAction
    letI : MulAction (FundamentalGroup s hs) Frame := leftAction
    ∀ (eta : Frame) (gamma : FundamentalGroup s hs) (u : OriginalGroup),
      gamma • eta = right (G := SourceGroup) eta (scalarEquiv u) →
      ∀ x : Global.FiniteCompletion ℚ v ⊗[ℚ] A,
        primeTateMonodromyAt s hs htor hu B v gamma ((localFrame v eta) x) =
          (localFrame v eta) (x * ((localPoint v (u.unop)).val.1 : _)) := by
  let := auxiliaryStarRing D C
  let : MulAction SourceGroupᵐᵒᵖ Frame := rightAction
  let : MulAction (FundamentalGroup s hs) Frame := leftAction
  intro eta gamma u htranslate x
  obtain ⟨y, rfl⟩ := LinearMap.rTensor_surjective A
    (g := (AlgebraInvolution.finiteEvaluation v).toLinearMap) (finiteEvaluation_surjective v) x
  let a : Global.FiniteAdeles ℚ ⊗[ℚ] A := u.unop.val.1
  have hconj : fullMonodromy gamma (eta.1 y) = eta.1 (y * a) :=
    congrArg (fun xi : Frame => xi.1 y) htranslate
  let p := (Rat.HeightOneSpectrum.primesEquiv v).val
  let eval := AlgebraInvolution.changeCoefficients (A := A)
    (AlgebraInvolution.finiteEvaluation v)
  let project := PrimeComparison.rationalFullToPrime B (Over.mk s) p
  have heval (z : Global.FiniteAdeles ℚ ⊗[ℚ] A) :
      (localFrame v eta) (eval z) = project (eta.1 z) :=
    localFrameToPrime_evaluation B h X.actionObj.action A s v eta.1 z
  change primeTateMonodromyAt s hs htor hu B v gamma ((localFrame v eta) (eval y)) =
    (localFrame v eta) (eval y * eval a)
  calc
    _ = primeTateMonodromyAt s hs htor hu B v gamma (project (eta.1 y)) :=
      congrArg _ (heval y)
    _ = project (fullMonodromy gamma (eta.1 y)) :=
      (PrimeComparison.rationalFullToPrime_monodromy s hs htor B p hu gamma (eta.1 y)).symm
    _ = project (eta.1 (y * a)) := congrArg project hconj
    _ = (localFrame v eta) (eval (y * a)) := (heval _).symm
    _ = _ := congrArg (localFrame v eta) (map_mul eval y a)

set_option maxHeartbeats 1500000 in
/-- Inverse monodromy identifies with the local action of the inverse-unop
group element used by the coefficient representation. -/
theorem cmHarrisPrimeTateFrame_inv_action (v : Global.FinitePlace ℚ) :
    letI := auxiliaryStarRing D C
    letI : MulAction SourceGroupᵐᵒᵖ Frame := rightAction
    letI : MulAction (FundamentalGroup s hs) Frame := leftAction
    ∀ (eta : Frame) (gamma : FundamentalGroup s hs) (u : OriginalGroup),
      gamma • eta = right (G := SourceGroup) eta (scalarEquiv u) →
      ∀ x : Global.FiniteCompletion ℚ v ⊗[ℚ] A,
        primeTateMonodromyAt s hs htor hu B v gamma⁻¹ ((localFrame v eta) x) =
          (localFrame v eta) (x * ((localPoint v (u.unop⁻¹)).val.1 : _)) := by
  let := auxiliaryStarRing D C
  let : MulAction SourceGroupᵐᵒᵖ Frame := rightAction
  let : MulAction (FundamentalGroup s hs) Frame := leftAction
  intro eta gamma u htranslate x
  let a := (localPoint v (u.unop)).val.1
  let m := primeTateMonodromyAt s hs htor hu B v
  have hforward := cmHarrisPrimeTateFrame_action s hs htor hu D C preservation composition
    unitCoherence associativity comparison symmetry stability square universality compatibility
    h X v eta gamma u htranslate (x * ↑a⁻¹)
  change m gamma ((localFrame v eta) (x * ↑a⁻¹)) = (localFrame v eta) (x * ↑a⁻¹ * ↑a)
    at hforward
  rw [mul_assoc, Units.inv_mul, mul_one] at hforward
  have hinv := (m gamma).symm_apply_eq.mpr hforward.symm
  rw [map_inv]
  change (m gamma).symm ((localFrame v eta) x) =
    (localFrame v eta) (x * ((localPoint v (u.unop⁻¹)).val.1 : _))
  rw [map_inv]
  exact hinv

end Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel
