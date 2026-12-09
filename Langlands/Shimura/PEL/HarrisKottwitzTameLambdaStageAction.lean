import Langlands.Shimura.Coefficients.EtaleAssociatedScalarCokernel
import Langlands.Shimura.PEL.HarrisKottwitzPointCountLambdaCovers
import Langlands.Shimura.PEL.HarrisKottwitzTameLambdaStage

/-! # The uniformizer quotient with tame residual action -/

noncomputable section

namespace Langlands.Shimura.CentralSimpleUnitaryData.HarrisKottwitzPrimeLocalTuple

open _root_.AlgebraicGeometry _root_.CategoryTheory _root_.CategoryTheory.Limits
open ModuleCat NumberField Opposite
open Langlands.Coefficients.AdicSystem
open Langlands.Geometry Langlands.Geometry.EtaleCohomologyAction
open Langlands.Global Langlands.Global.AdelicFunctoriality
open Langlands.Shimura.CompactOpenLevel Langlands.Shimura.Coefficients
open Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel Langlands.Shimura.PEL.KottwitzPointCount
open scoped ChangeOfRings Pointwise TensorProduct

set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1500000

variable {E F A : Type} [Field E] [NumberField E] [IsTotallyReal E]
variable [Field F] [NumberField F] [IsTotallyComplex F] [IsCMField F]
variable [Algebra E F] [Algebra.IsQuadraticExtension E F]
variable [Ring A] [Algebra E A] [Algebra F A] [IsScalarTower E F A]
variable [Algebra ℚ A] [IsScalarTower ℚ E A] [IsScalarTower ℚ F A] [Module.Finite ℚ A]
variable {n : ℕ} {D : CentralSimpleUnitaryData E F A n}
variable {L : Type} [Field L] [NumberField L] [IsCMField L]
variable [Algebra.IsQuadraticExtension ℚ L] [Algebra L F] {τ₀ : L →+* ℂ}
variable {C : HarrisSignatureCharts D.toSecondKindInvolution n
  (harrisCMSection E (algebraMap L F) τ₀)}
variable {p : ℕ} [Fact p.Prime] {Dat : HarrisKottwitzPrimeLocalDatum D C p}
variable (Kp : PrimeLocalHyperspecialLevel D C p Dat) (U : SmallTameLevel D p)
variable {K : Type} [Field K] [NumberField K]
variable {W : Type} [AddCommGroup W] [Module K W] [Module.Finite K W]
variable (ρ : (D.rationalInvolution.baseChange K).AlgebraicRepresentation W)
variable (ℓ : PrimeToFinitePlace p) (lam : FinitePlacesAbove K ℓ.1)

private local instance : lam.1.asIdeal.LiesOver ℓ.1.asIdeal := lam.2

local notation "wide" U:arg => Kp.smallProductLevelFunctor.obj U
local notation "ordinary" => inverseOpposite (wide U).obj
local notation "Rcoeff" => HarrisCoefficientIntegers K ℓ.1
local notation "Oλ" => CoefficientIntegers lam.1
local notation "𝔪" => IsLocalRing.maximalIdeal Oλ
local notation "ev" =>
  Pi.evalRingHom (fun l : FinitePlacesAbove K ℓ.1 => CoefficientIntegers l.1) lam
local notation "m" => harrisCoefficientPrime ℓ.1
local notation "hm" => harrisCoefficientPrime_ne_zero ℓ.1
local notation "fullLevel" k:arg => cmHarrisTameCoefficientLevel Kp ρ ℓ U m hm k
local notation "fullKernel" k:arg => (fullLevel k).obj.subgroup.subgroupOf U.obj.subgroup
local notation "Mλ" => cmHarrisTameLambdaLatticeAction Kp U ρ ℓ lam
local notation "lambdaKernel" k:arg => congruenceKernel 𝔪 Mλ k
local notation "G" k:arg => U.obj.subgroup ⧸ fullKernel k
local notation "Gλ" k:arg => U.obj.subgroup ⧸ lambdaKernel k
local notation "fullStage" k:arg => (harrisTorsionAction ρ ℓ.1 ordinary m k).V
local notation "lambdaStage" k:arg =>
  (powerReduction 𝔪 k).obj (cmHarrisTameLambdaLattice Kp U ρ ℓ lam).action.V
local notation "projectedStage" k:arg => (extendScalars ev).obj (fullStage k)
local notation "fullDiagram" => cmHarrisCoefficientDiagram D ρ ℓ.1 (wide U) m hm
local notation "fullCMLevel" k:arg => cmHarrisCoefficientLevel D ρ ℓ.1 (wide U) m hm k

private local instance (k : ℕ) : (fullKernel k).Normal :=
  cmHarrisTameCoefficientLevel_normal Kp ρ ℓ U m hm k

private local instance (k : ℕ) :
    ((wide (fullLevel k)).obj.subgroup.subgroupOf (wide U).obj.subgroup).Normal :=
  smallProductLevel_normal Kp

/-- The full tame quotient maps to the single-place congruence quotient at the same exponent. -/
def cmHarrisTameLambdaResidualMap (k : ℕ) : G k →* Gλ k :=
  QuotientGroup.map _ _ (MonoidHom.id _) (fun g hg =>
    (mem_cmHarrisTameLambdaLevel Kp U ρ ℓ lam k g).mp
      (cmHarrisTameCoefficientLevel_le_lambda Kp U ρ ℓ lam k hg))

@[simp] theorem cmHarrisTameLambdaResidualMap_mk (k : ℕ) (g : U.obj.subgroup) :
    cmHarrisTameLambdaResidualMap Kp U ρ ℓ lam k (QuotientGroup.mk g) =
      QuotientGroup.mk g := rfl

/-- Insertion with the identity at the hyperspecial factor realizes the full tame
quotient as the full coefficient diagram's residual group. -/
def cmHarrisTameFullResidualEquiv (k : ℕ) :
    G k ≃* SmallCMResidualGroup D (wide U) (fullCMLevel k) :=
  (cmTameResidualEquiv (U := U) (V := fullLevel k) Kp).trans
    (QuotientGroup.quotientMulEquivOfEq (congrArg
      (fun V : SmallCMLevel D => V.obj.subgroup.subgroupOf (wide U).obj.subgroup)
      (cmHarrisTameCoefficientLevel_product Kp ρ ℓ U m hm k)))

/-- The full coefficient module with its action written on the tame residual group. -/
def cmHarrisTameFullStageAction (k : ℕ) : Action (ModuleCat.{0} Rcoeff) (G k) where
  V := fullStage k
  ρ := ((fullDiagram).ρ (op k)).comp (cmHarrisTameFullResidualEquiv Kp U ρ ℓ k).toMonoidHom

/-- The single-place coefficient action restricted to the full tame residual group. -/
def cmHarrisTameLambdaStageAction (k : ℕ) : Action (ModuleCat.{0} Oλ) (G k) where
  V := lambdaStage k
  ρ := ((congruenceCoefficientDiagram 𝔪 Mλ).ρ (op k)).comp
    (cmHarrisTameLambdaResidualMap Kp U ρ ℓ lam k)

local notation "fullAction" => cmHarrisTameFullStageAction Kp U ρ ℓ
local notation "lambdaAction" => cmHarrisTameLambdaStageAction Kp U ρ ℓ lam

/-- At each positive exponent the single-place action is the restriction of the
point-count coefficient action. -/
theorem cmHarrisTameLambdaStageAction_succ (r : ℕᵒᵖ) :
    lambdaAction (r.unop + 1) =
      (Action.res _ (cmHarrisTameLambdaResidualMap Kp U ρ ℓ lam (r.unop + 1))).obj
        ((cmHarrisPointCountLambdaModules Kp U ρ ℓ lam).action r) := rfl

private theorem fullStageAction_mk (k : ℕ) (g : U.obj.subgroup) (x : fullStage k) :
    ((fullAction k).ρ (QuotientGroup.mk g)).asHom x =
      ((harrisTorsionAction ρ ℓ.1 ordinary m k).ρ (cmTameOrdinaryLevelHom Kp U g)).asHom x := by
  obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  rfl

private def stageProjection {π : Oλ} (hπ : Irreducible π) (k : ℕ) :
    projectedStage k ⟶ lambdaStage k :=
  let e := cmHarrisTameLambdaUniformizerStageIso Kp U ρ ℓ lam hπ k
  cokernel.π (π ^ k • 𝟙 (projectedStage k)) ≫ e.hom

omit [IsCMField F] in
private theorem stageProjection_one_tmul {π : Oλ} (hπ : Irreducible π)
    (k : ℕ) (x : fullStage k) :
    stageProjection Kp U ρ ℓ lam hπ k ((1 : Oλ) ⊗ₜ[Rcoeff, ev] x) =
      cmHarrisTameLambdaReduction Kp U ρ ℓ lam k x := by
  obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  exact cmHarrisTameLambdaUniformizerStageIso_hom_projection Kp U ρ ℓ lam hπ k x

/-- The uniformizer quotient after extending scalars is equivariant for the full tame
residual group. -/
def cmHarrisTameLambdaStageQuotient {π : Oλ} (hπ : Irreducible π) (k : ℕ) :
    ((extendScalars.{0, 0, 0} ev).mapAction (G k)).obj (fullAction k) ⟶ lambdaAction k where
  hom := stageProjection Kp U ρ ℓ lam hπ k
  comm := by
    intro g
    induction g using QuotientGroup.induction_on with
    | H g =>
      change (extendScalars ev).map ((fullAction k).ρ (QuotientGroup.mk g)).asHom ≫
          stageProjection Kp U ρ ℓ lam hπ k =
        stageProjection Kp U ρ ℓ lam hπ k ≫ ((torsionAction 𝔪 Mλ k).ρ g).asHom
      apply ExtendScalars.hom_ext
      intro x
      simp only [ModuleCat.comp_apply, ExtendScalars.map_tmul, fullStageAction_mk]
      change stageProjection Kp U ρ ℓ lam hπ k ((1 : Oλ) ⊗ₜ[Rcoeff, ev]
          (((harrisTorsionAction ρ ℓ.1 ordinary m k).ρ (cmTameOrdinaryLevelHom Kp U g)).asHom x)) =
        ((torsionAction 𝔪 Mλ k).ρ g).asHom
          (stageProjection Kp U ρ ℓ lam hπ k ((1 : Oλ) ⊗ₜ[Rcoeff, ev] x))
      rw [stageProjection_one_tmul, stageProjection_one_tmul]
      exact cmHarrisTameLambdaReduction_action Kp U ρ ℓ lam k g x

/-- The equivariant quotient sends a tensor with coefficient one to the
single-place reduction of its full torsion coefficient. -/
theorem cmHarrisTameLambdaStageQuotient_one_tmul {π : Oλ} (hπ : Irreducible π)
    (k : ℕ) (x : fullStage k) :
    (cmHarrisTameLambdaStageQuotient Kp U ρ ℓ lam hπ k).hom ((1 : Oλ) ⊗ₜ[Rcoeff, ev] x) =
      cmHarrisTameLambdaReduction Kp U ρ ℓ lam k x :=
  stageProjection_one_tmul Kp U ρ ℓ lam hπ k x

/-- On a finite geometric torsor for the full tame group, the scalar cokernel of
its full associated sheaf gives the associated single-place coefficient sheaf. -/
def cmHarrisTameLambdaStageAssociatedIso {π : Oλ} (hπ : Irreducible π)
    (k : ℕ) {X : Scheme.{0}}
    (Y : Action X.Etale (G k)) (hY : IsFiniteGeometricTorsor X Y) :
    cokernel (π ^ k • 𝟙 ((sheafExtendScalars ev X).obj
      ((etaleAssociatedFunctor X Y).obj (fullAction k)))) ≅
      (etaleAssociatedFunctor X Y).obj (lambdaAction k) :=
  etaleAssociatedScalarCokernelIso ev Y hY (π ^ k)
    (M := fullAction k) (N := lambdaAction k)
    (cmHarrisTameLambdaStageQuotient Kp U ρ ℓ lam hπ k)
    (cmHarrisTameLambdaUniformizerStageIso Kp U ρ ℓ lam hπ k) rfl

/-- The comparison induces the equivariant lattice projection on associated sheaves. -/
@[reassoc] theorem cmHarrisTameLambdaStageAssociatedIso_projection {π : Oλ} (hπ : Irreducible π)
    (k : ℕ) {X : Scheme.{0}}
    (Y : Action X.Etale (G k)) (hY : IsFiniteGeometricTorsor X Y) :
    cokernel.π _ ≫ (cmHarrisTameLambdaStageAssociatedIso Kp U ρ ℓ lam hπ k Y hY).hom =
      (constantAssociatedExtendScalarsComparison ev X Y).app (fullAction k) ≫
        (etaleAssociatedFunctor X Y).map (cmHarrisTameLambdaStageQuotient Kp U ρ ℓ lam hπ k) :=
  etaleAssociatedScalarCokernelIso_projection ev Y hY (π ^ k)
    (M := fullAction k) (N := lambdaAction k)
    (cmHarrisTameLambdaStageQuotient Kp U ρ ℓ lam hπ k)
    (cmHarrisTameLambdaUniformizerStageIso Kp U ρ ℓ lam hπ k) rfl

end Langlands.Shimura.CentralSimpleUnitaryData.HarrisKottwitzPrimeLocalTuple
