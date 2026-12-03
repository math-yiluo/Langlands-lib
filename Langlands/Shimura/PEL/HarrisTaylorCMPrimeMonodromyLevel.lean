import Langlands.Shimura.PEL.HarrisTaylorCMSmallLevelMonodromy
import Langlands.Shimura.PEL.HarrisTaylorCMCoefficientReduction
import Langlands.AbelianScheme.Tate.AdelicFramePrimeInjective

/-! # Trivial prime-adic monodromy and the coefficient congruence levels

If an element `γ` of the fundamental group moves a Harris adelic frame `η` by the right
action of an element `u` of the finite adelic group, and `γ` acts trivially on the rational
`p`-adic Tate module, then the component of `u` at `p` is the identity. Elements of a CM
level with trivial component at `p` act trivially on every reduction of Harris's integral
coefficient lattice at `p`, so they lie in every coefficient congruence level at `p`. See
`HarrisTaylorCMPrimeMonodromyLevel.md`.
-/

noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj TensorProduct

set_option autoImplicit false
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true

private local instance (p : Nat.Primes) : Fact p.val.Prime := ⟨p.property⟩

namespace Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel

open NumberField _root_.Algebra Langlands.AbelianScheme HarrisPolarizedWeilLevel
open Langlands.AlgebraicGeometry.Picard Langlands.Scheme.Modules
open Langlands.AlgebraicGeometry.FiniteEtale Langlands.GroupScheme
open Langlands.AbelianScheme.Tate
open GroupScheme.Tate (Index)

section Monodromy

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

/-- **Trivial prime monodromy forces a trivial local component.** If `γ • η = η · u` for a
Harris adelic frame `η` and `γ` acts trivially on the rational prime Tate module at the
prime of `v`, then the component of `u` at `v` is the identity. -/
theorem pointsMap_eq_one_of_primeTateMonodromyAt_eq_one (v : Global.FinitePlace ℚ) :
    letI := auxiliaryStarRing D C
    letI : MulAction SourceGroupᵐᵒᵖ Frame := rightAction
    letI : MulAction (FundamentalGroup s hs) Frame := leftAction
    ∀ (eta : Frame) (gamma : FundamentalGroup s hs) (u : OriginalGroup),
      gamma • eta = right (G := SourceGroup) eta (scalarEquiv u) →
      primeTateMonodromyAt s hs htor hu B v gamma = 1 →
      D.rationalInvolution.pointsMap (AlgebraInvolution.finiteEvaluation v) u.unop = 1 := by
  let := auxiliaryStarRing D C
  let : MulAction SourceGroupᵐᵒᵖ Frame := rightAction
  let : MulAction (FundamentalGroup s hs) Frame := leftAction
  intro eta gamma u htranslate hprime
  let p := (Rat.HeightOneSpectrum.primesEquiv v).val
  let u' : (Global.FiniteAdeles ℚ) ⊗[ℚ] A := u.unop.val.1
  have hconj : fullMonodromy gamma (eta.1 1) = eta.1 (1 * u') :=
    congrArg (fun xi : Frame => xi.1 1) htranslate
  rw [one_mul] at hconj
  have hfix : PrimeComparison.rationalFullToPrime B (Over.mk s) p (eta.1 u') =
      PrimeComparison.rationalFullToPrime B (Over.mk s) p (eta.1 1) := by
    rw [← hconj]
    refine (PrimeComparison.rationalFullToPrime_monodromy s hs htor B p hu gamma
      (eta.1 1)).trans ?_
    change primeTateMonodromyAt s hs htor hu B v gamma _ = _
    rw [hprime]
    rfl
  have hloc := localFrameToPrime_injective B h X.actionObj.action A s v eta.1
    ((localFrameToPrime_evaluation B h X.actionObj.action A s v eta.1 u').trans
      (hfix.trans (localFrameToPrime_evaluation B h X.actionObj.action A s v eta.1 1).symm))
  have hcoeff : AlgebraInvolution.changeCoefficients (AlgebraInvolution.finiteEvaluation v)
      u' = 1 := by
    exact hloc.trans (map_one (AlgebraInvolution.changeCoefficients (A := A)
      (AlgebraInvolution.finiteEvaluation v)))
  let z := D.rationalInvolution.pointsMap (AlgebraInvolution.finiteEvaluation v) u.unop
  have hz : z.val.1 = 1 := Units.ext (by
    change AlgebraInvolution.changeCoefficients (AlgebraInvolution.finiteEvaluation v) u' = 1
    exact hcoeff)
  have hmem := ((D.rationalInvolution.baseChange (Global.FiniteCompletion ℚ v)).mem_similitudes_iff
    z.val).mp z.property
  rw [hz] at hmem
  have : IsSimpleRing A := D.simple
  have : Nontrivial ((Global.FiniteCompletion ℚ v) ⊗[ℚ] A) :=
    Module.FaithfullyFlat.rTensor_nontrivial (R := ℚ) (M := A) (Global.FiniteCompletion ℚ v)
  apply Subtype.ext
  apply Prod.ext
  · exact hz
  · apply Units.ext
    apply (algebraMap (Global.FiniteCompletion ℚ v)
      ((Global.FiniteCompletion ℚ v) ⊗[ℚ] A)).injective
    rw [← hmem]
    change (1 : (Global.FiniteCompletion ℚ v) ⊗[ℚ] A) *
      (D.rationalInvolution.baseChange (Global.FiniteCompletion ℚ v)).linear 1 =
      algebraMap (Global.FiniteCompletion ℚ v) ((Global.FiniteCompletion ℚ v) ⊗[ℚ] A) 1
    rw [one_mul, (D.rationalInvolution.baseChange (Global.FiniteCompletion ℚ v)).map_one,
      RingHom.map_one]

end Monodromy

section Coefficients

open Langlands.Global Langlands.Shimura.Coefficients

variable {E F A : Type}
  [Field E] [NumberField E] [IsTotallyReal E]
  [Field F] [NumberField F] [IsTotallyComplex F] [IsCMField F]
  [Algebra E F] [IsQuadraticExtension E F]
  [Ring A] [Algebra E A] [Algebra F A] [IsScalarTower E F A]
  [Algebra ℚ A] [IsScalarTower ℚ E A] [IsScalarTower ℚ F A]
  {d : ℕ} (D : CentralSimpleUnitaryData E F A d)
  [Module.Finite ℚ A]
  {K : Type} [Field K] [NumberField K]
  {W : Type} [AddCommGroup W] [Module K W] [Module.Finite K W]
  (ρ : (D.rationalInvolution.baseChange K).AlgebraicRepresentation W)
  (p : Global.FinitePlace ℚ) (U : SmallCMLevel D)

omit [IsCMField F] [IsScalarTower E F A] [IsScalarTower ℚ F A] in
/-- An element of a CM level whose component at `p` is the identity acts trivially on every
reduction of Harris's integral coefficient lattices at `p`. -/
theorem mem_cmHarrisCongruenceKernel_of_pointsMap_eq_one (m k : ℕ) (g : U.obj.subgroup)
    (hg : D.rationalInvolution.pointsMap (AlgebraInvolution.finiteEvaluation p)
      (MulOpposite.unop (g : D.rationalInvolution.FiniteAdelicPointsᵐᵒᵖ)) = 1) :
    g ∈ cmHarrisCongruenceKernel D ρ p U m k := by
  rw [mem_cmHarrisCongruenceKernel]
  intro l
  rw [mem_congruenceKernel]
  intro x
  congr 1
  apply Subtype.ext
  change ρ.placeAction p l.1
    ((MulOpposite.unop (g : D.rationalInvolution.FiniteAdelicPointsᵐᵒᵖ))⁻¹) x.1 = x.1
  change ρ.actVia _ (D.rationalInvolution.pointsMap (AlgebraInvolution.finiteEvaluation p)
    ((MulOpposite.unop (g : D.rationalInvolution.FiniteAdelicPointsᵐᵒᵖ))⁻¹)) x.1 = x.1
  rw [map_inv, hg, inv_one, map_one]
  rfl

/-- An element of a CM level whose component at `p` is the identity lies in every Harris
coefficient congruence level at `p`. -/
theorem mem_cmHarrisCoefficientLevel_of_pointsMap_eq_one (m : ℕ) (hm : m ≠ 0) (k : ℕ)
    (g : D.rationalInvolution.FiniteAdelicPointsᵐᵒᵖ) (hgU : g ∈ U.obj.subgroup)
    (hg : D.rationalInvolution.pointsMap (AlgebraInvolution.finiteEvaluation p)
      g.unop = 1) :
    g ∈ (cmHarrisCoefficientLevel D ρ p U m hm k).obj.subgroup := by
  have hmem : (⟨g, hgU⟩ : U.obj.subgroup) ∈
      (cmHarrisCoefficientLevel D ρ p U m hm k).obj.subgroup.subgroupOf U.obj.subgroup := by
    rw [cmHarrisCoefficientLevel_subgroupOf]
    exact mem_cmHarrisCongruenceKernel_of_pointsMap_eq_one D ρ p U m k ⟨g, hgU⟩ hg
  exact Subgroup.mem_subgroupOf.mp hmem

end Coefficients

end Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel
