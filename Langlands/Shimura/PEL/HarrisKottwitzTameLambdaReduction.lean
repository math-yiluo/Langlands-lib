import Langlands.Shimura.PEL.HarrisKottwitzTameLambdaTransport

/-! # Reduction of the single-place tame transporter -/

noncomputable section


open CategoryTheory NumberField Opposite
open scoped Pointwise
open scoped TensorProduct
open Langlands.Global Langlands.Global.AdelicFunctoriality
open Langlands.Coefficients.AdicSystem
open Langlands.Shimura.CompactOpenLevel Langlands.Shimura.Coefficients
open Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel Langlands.Shimura.PEL.KottwitzPointCount

set_option autoImplicit false
set_option hygiene false
set_option quotPrecheck false
set_option Elab.async false
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1500000

namespace Langlands.Shimura.CentralSimpleUnitaryData.HarrisKottwitzPrimeLocalTuple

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
local notation "ordinary" U:arg => inverseOpposite (wide U).obj
local notation "Rcoeff" => HarrisCoefficientIntegers K ℓ.1
local notation "Oλ" => CoefficientIntegers lam.1
local notation "𝔪" => IsLocalRing.maximalIdeal Oλ
local notation "ev" =>
  Pi.evalRingHom (fun l : FinitePlacesAbove K ℓ.1 => CoefficientIntegers l.1) lam
local notation "Λ" U:arg => (cmHarrisTameLambdaLattice Kp U ρ ℓ lam).carrier
local notation "full" U:arg => harrisLattice ρ ℓ.1 (ordinary U)
local notation "m" => harrisCoefficientPrime ℓ.1
local notation "Icoeff" => harrisCoefficientScalarIdeal K ℓ.1 m
local notation "lambdaPower" k:arg => (𝔪 ^ k • ⊤ : Submodule Oλ (Λ U))
local notation "fullStage" k:arg => (harrisTorsionAction ρ ℓ.1 (ordinary U) m k).V
local notation "lambdaStage" k:arg => (powerReduction 𝔪 k).obj (ModuleCat.of Oλ (Λ U))
local notation "component" => cmHarrisTameLambdaComponent Kp U ρ ℓ lam

private def scalarPowerQuotient {R S M N : Type} [CommRing R] [CommRing S]
    [AddCommGroup M] [Module R M] [AddCommGroup N] [Module S N]
    {φ : R →+* S} (f : M →ₛₗ[φ] N) {m₀ : ℕ} {I : Ideal S}
    (hm : (m₀ : S) ∈ I) (k : ℕ) :
    (M ⧸ (Ideal.span {(m₀ : R)} ^ k • ⊤ : Submodule R M)) →ₛₗ[φ]
      (N ⧸ (I ^ k • ⊤ : Submodule S N)) :=
  Submodule.mapQ _ _ f (by
    intro x hx
    obtain ⟨y, rfl⟩ := (mem_principalPower_smul_top (m₀ : R) k x).mp hx
    change f ((m₀ : R) ^ k • y) ∈ (I ^ k • ⊤ : Submodule S N)
    rw [map_smulₛₗ, map_pow, map_natCast]
    have h : Ideal.span {(m₀ : S)} ≤ I := (Ideal.span_singleton_le_iff_mem I).mpr hm
    exact Submodule.smul_mono_left (pow_le_pow_left' h k)
      ((mem_principalPower_smul_top (m₀ : S) k _).mpr ⟨f y, rfl⟩))

/-- The rational coefficient-prime reduction projects to the reduction by the
same power of the maximal ideal at the chosen coefficient place. -/
def cmHarrisTameLambdaReduction (k : ℕ) : fullStage k →ₛₗ[ev] lambdaStage k :=
  scalarPowerQuotient (M := ↥(full U)) (N := ↥(Λ U)) (m₀ := m) (I := 𝔪) component
    ((IsLocalRing.mem_maximalIdeal (m : Oλ)).mpr (harrisCoefficientPrime_not_isUnit ℓ.1 lam)) k

local notation "project" => cmHarrisTameLambdaReduction Kp U ρ ℓ lam

omit [IsCMField F] in
@[simp] theorem cmHarrisTameLambdaReduction_mk (k : ℕ) (x : full U) :
    project k (Submodule.Quotient.mk x) =
      Submodule.Quotient.mk (component x) := rfl

omit [IsCMField F] in
/-- The projection on reduction modules is surjective at each exponent. -/
theorem cmHarrisTameLambdaReduction_surjective (k : ℕ) :
    Function.Surjective (project k) := by
  intro y
  obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ y
  obtain ⟨x, hx⟩ := cmHarrisTameLambdaComponent_surjective Kp U ρ ℓ lam y
  exact ⟨Submodule.Quotient.mk x, congrArg Submodule.Quotient.mk hx⟩

omit [IsCMField F] in
/-- The projections commute with the adic transition maps. -/
theorem cmHarrisTameLambdaReduction_transition {i j : ℕ} (h : i ≤ j) (x : fullStage j) :
    project i (((transition Icoeff h).app (ModuleCat.of Rcoeff (full U))) x) =
      ((transition 𝔪 h).app (ModuleCat.of Oλ (Λ U))) (project j x) := by
  obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  rfl

omit [IsCMField F] in
/-- The projection on reductions intertwines the full level action with the
tame action through insertion with identity at the hyperspecial factor. -/
theorem cmHarrisTameLambdaReduction_action (k : ℕ) (g : U.obj.subgroup) (x : fullStage k) :
    project k
      (((harrisTorsionAction ρ ℓ.1 (ordinary U) m k).ρ
        (cmTameOrdinaryLevelHom Kp U g)).asHom.hom x) =
      ((torsionAction 𝔪 (cmHarrisTameLambdaLatticeAction Kp U ρ ℓ lam) k).ρ g).asHom.hom
        (project k x) := by
  obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  have h := congrFun (harrisLatticeComponentEquiv_action ρ ℓ.1 (ordinary U)
    (cmTameOrdinaryLevelHom Kp U g) x) lam
  exact congrArg (fun z : Λ U => (Submodule.Quotient.mk z : lambdaStage k)) h

variable {V : SmallTameLevel D p} (b : V ⟶ U)
variable {s t : ℕ} (f : (⟨wide V, s⟩ : CMScaledLevel D ρ ℓ.1) ⟶ ⟨wide U, t⟩)
variable (hf : f.hom = Kp.smallProductLevelFunctor.map b)
variable (hVU : (wide V).obj.subgroup ≤ (wide U).obj.subgroup)

local notation "forward" =>
  cmHarrisLatticeTransport D ρ ℓ.1 (X := ⟨wide V, s⟩) (Y := ⟨wide U, t⟩) f
local notation "reverse" =>
  harrisLatticeInclusion ρ ℓ.1 (ordinary U) (ordinary V) (inverseOpposite_mono hVU)
local notation "tame" => latticeTransport D ρ ℓ lam (Λ U) b.hom.element (m ^ (t - s))
  (cmHarrisTameLambdaTransport_preservesLattice Kp U ρ ℓ lam b f hf hVU)

omit [IsCMField F] in
/-- Projection to a single place carries the reduced weighted composite to
the reduced tame transporter with the same reverse weight. -/
theorem cmHarrisTameLambdaReduction_weightedTransport (d k : ℕ) (x : fullStage k) :
    project k (((powerReduction Icoeff k).map
      (ModuleCat.ofHom (R := Rcoeff) (X := full U) (Y := full U)
        ((d • reverse).comp forward))) x) =
      d • ((powerReduction 𝔪 k).map
        (ModuleCat.ofHom (R := Oλ) (X := Λ U) (Y := Λ U) tame)) (project k x) := by
  obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  let q : ↥(Λ U) →ₗ[Oλ] lambdaStage k :=
    ((quotientMap 𝔪 k).app (ModuleCat.of Oλ (Λ U))).hom
  change q (component (d • reverse (forward x))) = d • q (tame (component x))
  rw [← map_nsmul q]
  apply congrArg q
  apply Subtype.ext
  exact (cmHarrisTameLambdaComponent_weightedTransport Kp U ρ ℓ lam b f hf hVU d x).trans
    (mul_smul d (m ^ (t - s)) (tameLambdaAction D ρ ℓ lam b.hom.element (component x : _)))

end Langlands.Shimura.CentralSimpleUnitaryData.HarrisKottwitzPrimeLocalTuple
