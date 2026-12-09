import Langlands.Shimura.PEL.HarrisKottwitzNormalGenericEvaluation
import Langlands.Shimura.PEL.HarrisKottwitzTameLambdaStageAction

/-! # Clearing the two weights on the projected tame Hecke module -/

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
local notation "Λ" => (cmHarrisTameLambdaLattice Kp U ρ ℓ lam).carrier
local notation "lambdaStage" k:max =>
  (powerReduction 𝔪 k).obj (ModuleCat.of Oλ Λ)
local notation "fullStage" k:max => (harrisTorsionAction ρ ℓ.1 ordinary m k).V
local notation "project" => cmHarrisTameLambdaReduction Kp U ρ ℓ lam

/-- The coordinate map of a scaled tame transporter on a single-place stage. -/
def cmHarrisTameLambdaStageTransport (g : TameGroup D p) (a : ℕ)
    (ha : ∀ x : Λ, a • tameLambdaAction D ρ ℓ lam g x.1 ∈ Λ) (k : ℕ) :
    lambdaStage k ⟶ lambdaStage k :=
  (powerReduction 𝔪 k).map (ModuleCat.ofHom (latticeTransport D ρ ℓ lam Λ g a ha))

local notation "transport" => cmHarrisTameLambdaStageTransport Kp U ρ ℓ lam

omit [IsCMField F] in
private theorem stageTransport_clearScalars (g : TameGroup D p) (a b : ℕ)
    (ha : ∀ x : Λ, a • tameLambdaAction D ρ ℓ lam g x.1 ∈ Λ)
    (hb : ∀ x : Λ, b • tameLambdaAction D ρ ℓ lam g x.1 ∈ Λ)
    (k : ℕ) (y : lambdaStage k) :
    a • transport g b hb k y = b • transport g a ha k y := by
  obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ y
  let q := ((quotientMap 𝔪 k).app (ModuleCat.of Oλ Λ)).hom
  change a • q (latticeTransport D ρ ℓ lam Λ g b hb y) =
    b • q (latticeTransport D ρ ℓ lam Λ g a ha y)
  rw [← map_nsmul q, ← map_nsmul q]
  apply congrArg q
  apply Subtype.ext
  change a • (b • tameLambdaAction D ρ ℓ lam g y.1) =
    b • (a • tameLambdaAction D ρ ℓ lam g y.1)
  exact smul_comm a b _

variable {V : SmallTameLevel D p} (b : V ⟶ U)
variable {s t : ℕ}
variable (f : (⟨Kp.smallProductLevelFunctor.obj V, s⟩ : CMScaledLevel D ρ ℓ.1) ⟶
  ⟨Kp.smallProductLevelFunctor.obj U, t⟩)
variable (hf : f.hom = Kp.smallProductLevelFunctor.map b)
variable (hVU : (Kp.smallProductLevelFunctor.obj V).obj.subgroup ≤
  (Kp.smallProductLevelFunctor.obj U).obj.subgroup)

local notation "tameWeight" => m ^ (t - s)
local notation "reverseWeight" e:max => m ^ e
local notation "preserves" => cmHarrisTameLambdaTransport_preservesLattice Kp U ρ ℓ lam b f hf hVU

local notation "normalTorsion" e:max k:max =>
  (cmHarrisNormalLefschetzTorsionCoefficient D ρ ℓ.1 (wide U) (wide V) hVU e f k :
    fullStage k ⟶ fullStage k)

private theorem normalTorsion_project (e k : ℕ) (x : fullStage k) :
    (project k) ((normalTorsion e k).hom x) =
      (reverseWeight e) • ((transport b.hom.element tameWeight (preserves) k).hom (project k x)) := by
  let d := reverseWeight e
  let forward := cmHarrisLatticeTransport D ρ ℓ.1 f
  let reverse := harrisLatticeInclusion ρ ℓ.1 ordinary (inverseOpposite (wide V).obj)
    (inverseOpposite_mono hVU)
  let I := harrisCoefficientScalarIdeal K ℓ.1 m
  let w := (powerReduction I k).map
    (ModuleCat.ofHom (R := Rcoeff) (X := harrisLattice ρ ℓ.1 ordinary)
      (Y := harrisLattice ρ ℓ.1 ordinary) ((d • reverse).comp forward))
  have hw : (normalTorsion e k).hom x = w x := by
    obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ x
    change ((d • (cmHarrisTorsionTransport D ρ ℓ.1 f (le_refl k) ≫
      cmHarrisTorsionInclusion D ρ ℓ.1 hVU k))).hom (Submodule.Quotient.mk x) = w _
    rw [ModuleCat.hom_nsmul, LinearMap.smul_apply]
    change d • (cmHarrisTorsionInclusion D ρ ℓ.1 hVU k).hom
      ((cmHarrisTorsionTransport D ρ ℓ.1 f (le_refl k)).hom (Submodule.Quotient.mk x)) = w _
    rw [cmHarrisTorsionTransport_mk, cmHarrisTorsionInclusion_mk]
    rw [← Submodule.Quotient.mk_smul]
    rfl
  rw [hw]
  exact cmHarrisTameLambdaReduction_weightedTransport Kp U ρ ℓ lam b f hf hVU d k x

local notation "extend" => ModuleCat.extendScalars.{0, 0, 0} ev
local notation "fullLevel" k:max =>
  cmHarrisTameCoefficientLevel Kp ρ ℓ U m (harrisCoefficientPrime_ne_zero ℓ.1) k

private local instance (k : ℕ) :
    ((fullLevel k).obj.subgroup.subgroupOf U.obj.subgroup).Normal :=
  cmHarrisTameCoefficientLevel_normal Kp ρ ℓ U m (harrisCoefficientPrime_ne_zero ℓ.1) k

local notation "projection" hπ:max k:max =>
  ((cmHarrisTameLambdaStageQuotient Kp U ρ ℓ lam hπ k).hom :
    (extend).obj (fullStage k) ⟶ lambdaStage k)

include hf in
/-- The projected normal coefficient and any scaled tame transporter agree after multiplying
each by the weight of the other. The normal weight includes the weight of the reverse leg. -/
@[reassoc]
theorem cmHarrisNormalLefschetzTorsionCoefficient_project_clearScalars
    {π : Oλ} (hπ : Irreducible π) (e k a : ℕ)
    (ha : ∀ x : Λ, a • tameLambdaAction D ρ ℓ lam b.hom.element x.1 ∈ Λ) :
    a • ((extend).map (normalTorsion e k) ≫ projection hπ k) =
      (reverseWeight e * tameWeight) • (projection hπ k ≫ transport b.hom.element a ha k) := by
  apply ExtendScalars.hom_ext
  intro x
  change a • (projection hπ k) ((1 : Oλ) ⊗ₜ[Rcoeff, ev] (normalTorsion e k).hom x) =
    (reverseWeight e * tameWeight) • (transport b.hom.element a ha k).hom
      ((projection hπ k) ((1 : Oλ) ⊗ₜ[Rcoeff, ev] x))
  rw [cmHarrisTameLambdaStageQuotient_one_tmul, cmHarrisTameLambdaStageQuotient_one_tmul,
    normalTorsion_project Kp U ρ ℓ lam b f hf hVU, smul_comm a (reverseWeight e), mul_smul]
  exact congrArg ((reverseWeight e) • ·)
    (stageTransport_clearScalars Kp U ρ ℓ lam b.hom.element a tameWeight ha (preserves) k (project k x))

end Langlands.Shimura.CentralSimpleUnitaryData.HarrisKottwitzPrimeLocalTuple
