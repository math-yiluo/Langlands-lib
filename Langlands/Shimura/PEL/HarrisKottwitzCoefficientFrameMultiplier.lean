import Langlands.Shimura.PEL.HarrisKottwitzCoefficientTateFrame
import Langlands.AbelianScheme.Tate.TwistPrimeMultiplier
import Langlands.Shimura.PEL.RationalInput

/-! # Local scalars and multipliers in the Harris Tate frame -/
noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj TensorProduct

set_option autoImplicit false
set_option quotPrecheck false
set_option hygiene false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true

private local instance (p : Nat.Primes) : Fact p.val.Prime := ⟨p.property⟩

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

/-- The comparison of the scalar fields of local frame coordinates and prime
Tate vectors as rational algebras. -/
def primeFrameFieldEquiv (v : Global.FinitePlace ℚ) : Global.FiniteCompletion ℚ v ≃ₐ[ℚ]
    ℚ_[(Rat.HeightOneSpectrum.primesEquiv v).val] :=
  (Rat.HeightOneSpectrum.adicCompletion.padicEquiv v).toAlgEquiv

/-- Local coordinates are semilinear for the canonical field comparison. -/
theorem localFrameToPrimeEquiv_smul (v : Global.FinitePlace ℚ) :
    letI := scalarExtensionAlgebraModule D V Af
    ∀ (eta : AdelicFrame B h i (Af ⊗[ℚ] V) s) (l : Global.FiniteCompletion ℚ v)
        (x : Global.FiniteCompletion ℚ v ⊗[ℚ] V),
      localFrameToPrimeEquiv B h i V s v eta (l • x) =
        primeFrameFieldEquiv v l • localFrameToPrimeEquiv B h i V s v eta x := by
  let := scalarExtensionAlgebraModule D V Af
  intro eta l x
  induction x using TensorProduct.inductionOn with
  | tmul r y =>
    simp only [TensorProduct.smul_tmul', smul_eq_mul, localFrameToPrimeEquiv_apply,
      localFrameToPrime_tmul, map_mul, mul_smul]
    rfl
  | add x y hx hy => rw [smul_add, _root_.map_add, hx, hy, _root_.map_add, smul_add]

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
local notation "localPoint" v:max u:max =>
  D.rationalInvolution.pointsMap (AlgebraInvolution.finiteEvaluation v) u

local notation "Af" => Global.FiniteAdeles ℚ
local notation "Vf" => Af ⊗[ℚ] A
local notation "ψ" => (D.harrisHodgePELForm C).baseChange Af
local notation "P" => (fun _ : ℕ => True)
local notation "pairing" => adelicWeilAlongHomBilinearMap preservation composition
  unitCoherence associativity comparison symmetry stability X.hasDual X.geometry
  X.inversePoincare X.evaluation compatibility (Over.mk s) X.polarization P h
local notation "twisted" => weilFiniteAdeleTwistedMonodromyRepresentation preservation
  composition unitCoherence associativity comparison symmetry stability compatibility
  rationalWeilGeometricTransport X.hasDual X.geometry X.inversePoincare X.evaluation
  X.polarization h X.actionObj.action s hs htor P hu (hμfin := hμfin) (hμet := hμet)
local notation "χ" => TateTwist.Geometry.sectionFiniteAdeleRepresentation (s := s)
  (hs := hs) P (hμfin := hμfin) (hμet := hμet) h

set_option maxHeartbeats 2600000 in
/-- An exponent for inverse monodromy on prime-power roots of unity determines
the multiplier of the inverse local point of the frame translate. -/
theorem cmHarrisPrimeTateFrame_inv_multiplier [IsAlgClosed Ω] [CharZero Ω]
    (v : Global.FinitePlace ℚ) (q : ℕ) :
    letI := auxiliaryStarRing D C
    letI : MulAction SourceGroupᵐᵒᵖ Frame := rightAction
    letI : MulAction (FundamentalGroup s hs) Frame := leftAction
    ∀ (eta : Frame) (gamma : FundamentalGroup s hs) (u : OriginalGroup),
      gamma • eta = right (G := SourceGroup) eta (scalarEquiv u) →
      TateTwist.Geometry.HasTwistExponent s hs (Rat.HeightOneSpectrum.primesEquiv v).val gamma⁻¹ q →
      (AlgebraInvolution.Points.multiplier D.rationalInvolution (Global.FiniteCompletion ℚ v)
        (localPoint v (u.unop⁻¹)) : Global.FiniteCompletion ℚ v) = q := by
  let := auxiliaryStarRing D C
  let : MulAction SourceGroupᵐᵒᵖ Frame := rightAction
  let : MulAction (FundamentalGroup s hs) Frame := leftAction
  intro eta gamma u htranslate hexp
  let : Nontrivial A := Module.nontrivial_of_finrank_pos (R := F) (by
    rw [D.dimension]
    exact pow_pos (Nat.zero_lt_one.trans D.rank_gt_one) _)
  let := TateTwist.Divisibility.finiteAdeleModule Γ((Over.mk s).left, ⊤) P h
  let := GroupScheme.Tate.finiteAdeleModule (B).toGrp (Over.mk s) P h
  let := finiteAdeleAlgebraModule B (Over.mk s) P h X.actionObj.action
  let δ := u.unop⁻¹
  let a : Af := AlgebraInvolution.Points.multiplier D.rationalInvolution Af δ
  have hact (x : Vf) : fullMonodromy gamma⁻¹ (eta.1 x) = eta.1 (x * (δ.val.1 : Vf)) := by
    have he (y : Vf) : fullMonodromy gamma (eta.1 y) = eta.1 (y * (u.unop.val.1 : Vf)) :=
      congrArg (fun xi : Frame => xi.1 y) htranslate
    have h' := he (x * (δ.val.1 : Vf))
    change fullMonodromy gamma (eta.1 (x * (δ.val.1 : Vf))) =
      eta.1 (x * (↑u.unop.val.1⁻¹ : Vf) * (u.unop.val.1 : Vf)) at h'
    rw [mul_assoc, Units.inv_mul, mul_one] at h'
    rw [map_inv]
    exact (fullMonodromy gamma).symm_apply_eq.mpr h'.symm
  obtain ⟨t, ht⟩ := eta.2
  obtain ⟨x, y, hxy⟩ := Langlands.Algebra.bilinForm_baseChange_attains_one (R := Af)
    (D.harrisHodgePELForm C)
    (Langlands.Algebra.bilinForm_attains_one _ (D.harrisHodgePELForm_nondegenerate C))
  have hψ : ψ (x * (δ.val.1 : Vf)) (y * (δ.val.1 : Vf)) = a * ψ x y :=
    (D.harrisHodgePELBaseChangeSimilitudesEquiv C Af (MulOpposite.op δ)).property x y
  have htw := (twisted gamma⁻¹).property (eta.1 x) (eta.1 y)
  change pairing (fullMonodromy gamma⁻¹ (eta.1 x)) (fullMonodromy gamma⁻¹ (eta.1 y)) =
    χ gamma⁻¹ (pairing (eta.1 x) (eta.1 y)) at htw
  rw [hact, hact, ht, ht, hψ, hxy, mul_one] at htw
  apply TateTwist.Geometry.local_multiplier_of_twistExponent s hs v
    (hμfin := hμfin) (hμet := hμet) h gamma⁻¹ q hexp a
  intro z
  obtain ⟨r, rfl⟩ := t.surjective z
  have hr : t r = r • t 1 := by rw [← t.map_smul, smul_eq_mul, mul_one]
  rw [hr, map_smul, ← htw, ← t.map_smul, ← t.map_smul, ← t.map_smul,
    smul_eq_mul, smul_eq_mul, smul_eq_mul, mul_one, mul_comm]

end Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel
