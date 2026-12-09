import Langlands.Shimura.PEL.HarrisKottwitzPointCountHeckeCoverTower
import Langlands.Shimura.PEL.HarrisKottwitzPointCountLambdaCoefficients
import Langlands.Shimura.PEL.HarrisTaylorCMScaledLevels

/-! # Integral lattice transport on the common tame Hecke diagram -/

noncomputable section

namespace Langlands.Shimura.CentralSimpleUnitaryData.HarrisKottwitzPrimeLocalTuple

open NumberField Global Langlands.Global.AdelicFunctoriality
open Langlands.AbelianScheme Langlands.AbelianScheme.PolarizedFiniteLevel
open Langlands.AlgebraicGeometry Langlands.AlgebraicGeometry.FiniteEtale Langlands.AlgebraicGeometry.Picard
open Langlands.Shimura.CompactOpenLevel Langlands.Shimura.Coefficients Langlands.GaloisRepresentation
open Langlands.Shimura.PEL.HarrisPolarizedWeilLevel Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel
open _root_.AlgebraicGeometry _root_.CategoryTheory _root_.CategoryTheory.Limits Opposite

set_option autoImplicit false
set_option Elab.async false
set_option hygiene false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1500000

variable {E F A : Type} [Field E] [NumberField E] [IsTotallyReal E]
variable [Field F] [NumberField F] [IsTotallyComplex F] [IsCMField F]
variable [Algebra E F] [Algebra.IsQuadraticExtension E F]
variable [Ring A] [Algebra E A] [Algebra F A] [IsScalarTower E F A]
variable [Algebra ℚ A] [IsScalarTower ℚ E A] [IsScalarTower ℚ F A]
variable {n : ℕ} {D : CentralSimpleUnitaryData E F A n}
variable {L : Type} [Field L] [NumberField L] [IsCMField L]
variable [Algebra.IsQuadraticExtension ℚ L] [Algebra L F] {τ₀ : L →+* ℂ}
variable {C : HarrisSignatureCharts D.toSecondKindInvolution n
  (harrisCMSection E (algebraMap L F) τ₀)}
variable {p : ℕ} [Fact p.Prime] {Dat : HarrisKottwitzPrimeLocalDatum D C p}
variable (Kp : PrimeLocalHyperspecialLevel D C p Dat)
variable {P : Prerequisites.{0}} {h : Global.RationalProfiniteIntegerAdeleComparison}
variable {hAway : Global.PrimeToRationalProfiniteIntegerAdeleComparison h p}
variable {compatibility : RelativeFiniteWeilTransitionStatement.{0}}
variable (hRep : IntegralRepresentabilityStatement Dat P hAway compatibility)
variable (hEtale : IntegralLevelMapFiniteEtaleStatement Dat P hAway compatibility)
variable (dualityNaturality : DualAbelianBaseChangeNaturalityStatement.{0})
variable (existence : RelativeDualSchemeExistenceStatement.{0})
variable (geometry : RelativeDualSchemeGeometryStatement.{0})
variable (hGen : GenericFibreComparisonStatement D C P dualityNaturality compatibility hAway Dat Kp)
variable (q : CMRepresentabilityStatement D C P.preservation P.composition P.unitCoherence
  P.associativity P.comparison P.symmetry P.stability P.square P.universality
  dualityNaturality P.polarizationBaseChange compatibility h torsionFiniteEtale)
variable (hRigid : ∀ U : SmallCMLevel D, CMGeometricCoarseRigidity D C P.preservation P.composition
  P.unitCoherence P.associativity P.comparison P.symmetry P.stability P.square P.universality
  compatibility h torsionFiniteEtale U.obj)
variable [Module.Finite ℚ A] {K : Type} [Field K] [NumberField K]
variable {Vcoeff : Type} [AddCommGroup Vcoeff] [Module K Vcoeff] [Module.Finite K Vcoeff]
variable (U : SmallTameLevel D p)
variable (ρ : (D.rationalInvolution.baseChange K).AlgebraicRepresentation Vcoeff)
variable (ℓ : PrimeToFinitePlace p) (lam : FinitePlacesAbove K ℓ.1) (g : TameGroup D p)
variable (v : FinitePlacesAbove F (rationalPrimePlace p))

private local instance : lam.1.asIdeal.LiesOver ℓ.1.asIdeal := lam.2

open Langlands.Coefficients.AdicSystem Langlands.Shimura.PEL.KottwitzPointCount

local notation "Oλ" => CoefficientIntegers lam.1
local notation "𝔪" => IsLocalRing.maximalIdeal Oλ
local notation "red" r:arg => powerReduction 𝔪 (Opposite.unop r + 1)
local notation "coeff" => cmHarrisPointCountLambdaCoefficients Kp hRep hEtale dualityNaturality
  existence geometry hGen q hRigid U ρ ℓ lam v
local notation "leftGroupMap" => cmHarrisPointCountHeckeLeftFrameGroupMap Kp U ρ ℓ lam g
local notation "rightGroupMap" => cmHarrisPointCountHeckeRightFrameGroupMap Kp U ρ ℓ lam g
local notation "restrict" φ:arg => EquivariantDiagram.groupRestriction (ModuleCat.{0} Oλ) φ
local notation "W" => cmSmallTameHeckeLevel U g
local notation "leftSub" => heckeLeftSubgroupHom U.obj U.obj g
local notation "rightSub" => heckeRightSubgroupHom U.obj U.obj g
local notation "action" => tameLambdaAction D ρ ℓ lam

omit [IsCMField F] in
/-- A power of the coefficient prime carries the tame translate of the
    stable lattice at `U` into the stable lattice at `V`. -/
theorem exists_cmHarrisTameLambdaLattice_pow_smul_mem (V : SmallTameLevel D p) :
    ∃ e : ℕ, ∀ x ∈ (cmHarrisTameLambdaLattice Kp U ρ ℓ lam).carrier,
      harrisCoefficientPrime ℓ.1 ^ e • (action) g x ∈
        (cmHarrisTameLambdaLattice Kp V ρ ℓ lam).carrier := by
  let split := cmPrimeToSplit D p (Fact.out : p.Prime).ne_zero
  obtain ⟨e, he⟩ := exists_pow_smul_placeAction_mem ρ ℓ.1 lam.1
    (harrisCoefficientPrime ℓ.1) (harrisCoefficientPrime_valued_lt_one ℓ.1 lam)
    (MulOpposite.unop (awayHom split g))⁻¹
    (inverseOpposite (Kp.smallProductLevelFunctor.obj U).obj)
    (inverseOpposite (Kp.smallProductLevelFunctor.obj V).obj)
  have h : ρ.placeAction ℓ.1 lam.1 (MulOpposite.unop (awayHom split g))⁻¹ = (action) g :=
    cmHarrisPlaceAction_awayHom ρ ℓ lam g
  exact ⟨e, fun x hx => h ▸ he x hx⟩

private def successorReductionMap {R : Type} [CommRing R] [IsLocalRing R]
    {B B' : ModuleCat.{0} R} (b : B ⟶ B') :
    successorReductionSystem B ⟶ successorReductionSystem B' where
  app r := (powerReduction (IsLocalRing.maximalIdeal R) (r.unop + 1)).map b
  naturality _i _j f :=
    ((transition (IsLocalRing.maximalIdeal R) (Nat.succ_le_succ (leOfHom f.unop))).naturality b).symm

local notation "lattice" => (coeff).lattice
local notation "levelAction" k:arg => ModuleCat.ofHom (R := Oλ) (X := lattice) (Y := lattice)
  (latticeTransport D ρ ℓ lam (lattice) (k).1 1 (fun x => by simpa using (coeff).stable k x))

variable (m : ℕ) (hm : ∀ x : (lattice), m • (action) g x.1 ∈ (lattice))

local notation "transport" => ModuleCat.ofHom (R := Oλ) (X := lattice) (Y := lattice)
  (latticeTransport D ρ ℓ lam (lattice) g m hm)

private theorem latticeTransport_comm (k : (W).obj.subgroup) :
    (levelAction ((rightSub) k)) ≫ (transport) = (transport) ≫ (levelAction ((leftSub) k)) := by
  apply ModuleCat.hom_ext
  ext x
  change m • (action) g (1 • (action) (g⁻¹ * k.1 * (g⁻¹)⁻¹) x.1) =
    1 • (action) k.1 (m • (action) g x.1)
  simp only [one_nsmul, map_nsmul]
  apply congrArg fun y => m • y
  have h : g * (g⁻¹ * k.1 * (g⁻¹)⁻¹) = k.1 * g := by
    simp only [inv_inv, ← mul_assoc, mul_inv_cancel, one_mul]
  simpa only [map_mul, LinearEquiv.mul_apply] using congrArg (fun b => (action) b x.1) h

/-- Scaled lattice transport, reduced at every positive exponent, is equivariant
    from the coefficient action along the transporter leg to the action along
    the forgetting leg of the common Hecke cover. -/
def cmHarrisPointCountHeckeModuleTransport :
    ((restrict rightGroupMap).obj (coeff).modules) ⟶ ((restrict leftGroupMap).obj (coeff).modules) where
  hom := (coeff).reduction.hom ≫ successorReductionMap (transport) ≫ (coeff).reduction.inv
  comm r x := by
    induction x using QuotientGroup.induction_on with
    | H k =>
      change ((coeff).modules.ρ r ((cmHarrisPointCountHeckeRightFrameGroupHom
          Kp U ρ ℓ lam g r) (QuotientGroup.mk k))).asHom ≫ _ =
        _ ≫ ((coeff).modules.ρ r ((cmHarrisPointCountHeckeLeftFrameGroupHom
          Kp U ρ ℓ lam g r) (QuotientGroup.mk k))).asHom
      rw [cmHarrisPointCountHeckeRightFrameGroupHom_mk, cmHarrisPointCountHeckeLeftFrameGroupHom_mk]
      change ((coeff).modules.ρ r ((coeff).quotient r ((rightSub) k))).asHom ≫ _ =
        _ ≫ ((coeff).modules.ρ r ((coeff).quotient r ((leftSub) k))).asHom
      have hr := (coeff).reduction_action r ((rightSub) k)
      have hl := (coeff).reduction_action r ((leftSub) k)
      have hc := latticeTransport_comm Kp hRep hEtale dualityNaturality existence geometry
        hGen q hRigid U ρ ℓ lam g v m hm k
      apply (cancel_mono ((coeff).reduction.hom.app r)).mp
      simp only [NatTrans.comp_app, successorReductionMap, Category.assoc, Iso.inv_hom_id_app,
        Category.comp_id]
      rw [reassoc_of% hr, hl, Iso.inv_hom_id_app_assoc, ← Functor.map_comp, ← Functor.map_comp, hc]

end Langlands.Shimura.CentralSimpleUnitaryData.HarrisKottwitzPrimeLocalTuple
