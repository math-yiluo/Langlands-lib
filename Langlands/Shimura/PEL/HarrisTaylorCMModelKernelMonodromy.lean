import Langlands.Shimura.PEL.HarrisTaylorCMSublevelFiberMonodromy
import Langlands.Shimura.PEL.HarrisTaylorCMPrimeMonodromyLevel
import Langlands.AbelianScheme.Tate.PrimeModelMonodromy

/-! # Monodromy killed by a model fixes the coefficient level cover

Let `c` be a connected component of a represented CM level `U`, carrying the chosen
representative abelian scheme `A_c`, and suppose `A_c` is the base change of an abelian scheme
along a morphism `b` from the component to a scheme on which the prime of a finite place `ℓ` is
invertible. Then every element of the fundamental group of the component whose image under `b`
is trivial fixes a geometric point of every Harris coefficient level cover at `ℓ` over the base
point. See `HarrisTaylorCMModelKernelMonodromy.md`.
-/

noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj TensorProduct

set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option quotPrecheck false

private local instance (p : Nat.Primes) : Fact p.val.Prime := ⟨p.property⟩

namespace Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel

open NumberField _root_.Algebra Langlands.AbelianScheme HarrisPolarizedWeilLevel
open Langlands.AlgebraicGeometry.Picard Langlands.Scheme.Modules
open Langlands.AlgebraicGeometry.FiniteEtale Langlands.GroupScheme
open Langlands.AlgebraicGeometry
open GroupScheme.Tate (Index)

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

local notation "Bases" => AdmissibleCMBaseCategory D C preservation composition
  unitCoherence associativity comparison symmetry stability square universality
local notation "DisBases" => ComponentwiseAdmissibleCMBaseCategory D C preservation
  composition unitCoherence associativity comparison symmetry stability square universality
local notation "tower" => unpointedClassTower D C preservation composition unitCoherence
  associativity comparison symmetry stability square universality compatibility h htor
local notation "distower" => disconnectedClassTower D C preservation composition
  unitCoherence associativity comparison symmetry stability square universality
  compatibility h htor
local notation "pull" => unpointedClassTowerPullback D C preservation composition
  unitCoherence associativity comparison symmetry stability square universality
  dualityNaturality polarizationStability compatibility h htor
local notation "moduli" => smallLevelClassPresheafTower D C preservation composition
  unitCoherence associativity comparison symmetry stability square universality
  dualityNaturality polarizationStability compatibility h htor
local notation "baseTower" => representedCMBaseTower D C preservation composition
  unitCoherence associativity comparison symmetry stability square universality
  dualityNaturality polarizationStability compatibility h htor
local notation "component" => componentCMBase D C preservation composition unitCoherence
  associativity comparison symmetry stability square universality
local notation "componentHom" => componentCMBaseHomTo D C preservation composition
  unitCoherence associativity comparison symmetry stability square universality
local notation "universalAt" => cmUniversalClass D C preservation composition unitCoherence
  associativity comparison symmetry stability square universality dualityNaturality
  polarizationStability compatibility h htor
local notation "pointAt" => cmUniversalComponentPoint D C preservation composition
  unitCoherence associativity comparison symmetry stability square universality
  dualityNaturality polarizationStability compatibility h htor
local notation "representativeAt" => cmUniversalRepresentative D C preservation composition
  unitCoherence associativity comparison symmetry stability square universality
  dualityNaturality polarizationStability compatibility h htor
local notation "levelSubgroup" U => ((hodgeLevelFunctor D C).obj U).toSubgroup
local notation "Hsim" =>
  ScalarExtensionSimilitudes A A (Global.FiniteAdeles ℚ) (D.harrisHodgePELForm C)
local notation "geo" => rationalWeilGeometricTransport
local notation "FrameAt" X:max a:max => Tate.WeilAdelicFrame preservation composition
  unitCoherence associativity comparison symmetry stability (X).hasDual (X).geometry
  (X).inversePoincare (X).evaluation compatibility (X).polarization h (X).actionObj.action A
  (D.harrisHodgePELForm C) a
local notation "rightAt" X:max a:max => Tate.weilAdelicFrameRightAction preservation
  composition unitCoherence associativity comparison symmetry stability (X).hasDual
  (X).geometry (X).inversePoincare (X).evaluation compatibility (X).polarization h
  (X).actionObj.action A (D.harrisHodgePELForm C) a

variable (R : ∀ U : SmallCMLevel D,
  CMLevelRepresentation D C preservation composition unitCoherence associativity
    comparison symmetry stability square universality dualityNaturality
    polarizationStability compatibility h htor U)
  (U : SmallCMLevel D) (c : _root_.ConnectedComponents (R U).base.obj.left)
  [Module.Finite ℚ A]
  {K : Type} [Field K] [NumberField K]
  {W : Type} [AddCommGroup W] [Module K W] [Module.Finite K W]
  (ρ : (D.rationalInvolution.baseChange K).AlgebraicRepresentation W)
  (ℓ : Global.FinitePlace ℚ) (m : ℕ) (hm : m ≠ 0) (k : ℕ)

local notation "Vcoeff" => cmHarrisCoefficientLevel D ρ ℓ U m hm k
local notation "π" => ((baseTower R).map
  (smallCMInclusion D (cmHarrisCoefficientLevel_le D ρ ℓ U m hm k))).hom.left
local notation "Xc" => component (R U).base c
local notation "xbar" => pointAt (R U) c
local notation "rep" => representativeAt (R U) c
local notation "SourceGroup" => ScalarExtensionSimilitudePoints A A
  (Global.FiniteAdeles ℚ) (D.harrisHodgePELForm C)
local notation "scalarEquiv" => D.harrisFiniteAdelicScalarExtensionContinuousEquiv
  (D.harrisHodgePELUnit C) (D.harrisHodgePELUnit_skew C)

/-- **Monodromy killed by a model fixes a point of the coefficient level cover.** Suppose the
representative abelian scheme on the component `c` of the level `U` is the base change along
`b` of an abelian scheme `B` over a scheme `T` on which the prime of `ℓ` is invertible. If the
image of `σ` in the fundamental group of `T` is trivial, then the image of `σ` in the fundamental
group of the level fixes some geometric point, over the base point, of the forgetting map from
Harris's coefficient level at `ℓ`. -/
theorem exists_fiber_fixed_of_model_kernel [IsFinite π] [Etale π]
    (hs : ∀ Y : Cover (R U).base.obj.left,
      Finite (Fiber ((xbar).hom ≫ componentι (R U).base.obj.left c) Y))
    {T : Scheme.{0}} (b : (Xc).obj.left ⟶ T) (B : AbelianScheme T)
    (huT : ∀ n : ℕ,
      IsUnit (((Rat.HeightOneSpectrum.primesEquiv ℓ).val ^ n : ℕ) : Γ(T, ⊤)))
    (ht : ∀ Y : Cover T, Finite (Fiber ((xbar).hom ≫ b) Y))
    (σ : FundamentalGroup (xbar).hom (xbar).finiteFibers)
    (hσ : fundamentalGroupMap b (xbar).hom ((xbar).hom ≫ b) rfl (xbar).finiteFibers ht σ = 1) :
    letI := auxiliaryStarRing D C
    ∀ _e : (rep).1.actionObj.abelianScheme ≅ (AbelianScheme.baseChange b).obj B,
    ∃ y : Fiber ((xbar).hom ≫ componentι (R U).base.obj.left c) (cover π),
      fundamentalGroupMap (componentι (R U).base.obj.left c) (xbar).hom
        ((xbar).hom ≫ componentι (R U).base.obj.left c) rfl (xbar).finiteFibers hs σ • y = y := by
  let := auxiliaryStarRing D C
  intro e
  have : Module.Finite E A := Module.Finite.of_basis D.totallyRealBasis
  have : IsSimpleRing A := D.simple
  let := rightAt (rep).1 (xbar).hom
  let : MulAction SourceGroupᵐᵒᵖ (FrameAt (rep).1 (xbar).hom) := rightAt (rep).1 (xbar).hom
  let := Tate.weilAdelicFrameMonodromyAction preservation composition unitCoherence
    associativity comparison symmetry stability compatibility geo (rep).1.hasDual
    (rep).1.geometry (rep).1.inversePoincare (rep).1.evaluation (rep).1.polarization h
    (rep).1.actionObj.action A (D.harrisHodgePELForm C) (xbar).hom (xbar).finiteFibers htor
    (Xc).property.torsionUnits
  let := Tate.weilAdelicFrameActionsComm preservation composition unitCoherence associativity
    comparison symmetry stability compatibility geo (rep).1.hasDual (rep).1.geometry
    (rep).1.inversePoincare (rep).1.evaluation (rep).1.polarization h
    (rep).1.actionObj.action A (D.harrisHodgePELForm C) (xbar).hom (xbar).finiteFibers htor
    (Xc).property.torsionUnits
  obtain ⟨eta, heta⟩ := Quotient.exists_rep (rep).2.val
  change RightOrbit.mk (levelSubgroup U.obj) eta = (rep).2.val at heta
  refine exists_fiber_fixed_of_sublevelOrbit_fixed D C preservation composition unitCoherence
    associativity comparison symmetry stability square universality dualityNaturality
    polarizationStability compatibility h htor R U Vcoeff
    (cmHarrisCoefficientLevel_le D ρ ℓ U m hm k) c hs eta heta σ ?_
  have hfixed : RightOrbit.mk (levelSubgroup U.obj) eta ∈
      MulAction.fixedPoints (FundamentalGroup (xbar).hom (xbar).finiteFibers)
        (RightOrbit (FrameAt (rep).1 (xbar).hom) (levelSubgroup U.obj)) := by
    rw [heta]
    exact (rep).2.property
  obtain ⟨g, hg, hframe⟩ := (RightOrbit.mk_mem_fixedPoints _ eta).mp hfixed σ
  let u : D.rationalInvolution.FiniteAdelicPointsᵐᵒᵖ := (scalarEquiv).symm g
  have hu_mem : u ∈ U.obj.subgroup :=
    (hodgeLevelFunctor_obj_mem D C U.obj u).mp
      (by simpa only [u, ContinuousMulEquiv.apply_symm_apply] using hg)
  have htranslate : σ • eta = right (G := SourceGroup) eta (scalarEquiv u) := by
    simpa only [u, ContinuousMulEquiv.apply_symm_apply] using hframe
  have hprime : primeTateMonodromyAt (xbar).hom (xbar).finiteFibers htor
      (Xc).property.torsionUnits (rep).1.actionObj.abelianScheme ℓ σ = 1 :=
    Tate.PrimeAdic.rationalMonodromyRepresentation_eq_one_of_model b (xbar).hom (xbar).finiteFibers
      ht htor e _ _ huT σ hσ
  have hloc := pointsMap_eq_one_of_primeTateMonodromyAt_eq_one (xbar).hom (xbar).finiteFibers
    htor (Xc).property.torsionUnits D C preservation composition unitCoherence associativity
    comparison symmetry stability square universality compatibility h (rep).1 ℓ eta σ u
    htranslate hprime
  have huV := mem_cmHarrisCoefficientLevel_of_pointsMap_eq_one D ρ ℓ U m hm k u hu_mem hloc
  rw [RightOrbit.smul_mk]
  exact ((RightOrbit.mk_eq_mk (levelSubgroup (Vcoeff).obj) eta (σ • eta)).mpr
    ⟨scalarEquiv u, (hodgeLevelFunctor_obj_mem D C (Vcoeff).obj u).mpr huV, htranslate⟩).symm

end Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel
