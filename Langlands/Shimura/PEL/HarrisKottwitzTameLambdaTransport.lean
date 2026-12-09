import Langlands.Shimura.PEL.HarrisKottwitzTameLambdaLevel
import Langlands.Shimura.PEL.HarrisKottwitzPointCountCoefficients
import Langlands.Shimura.PEL.HarrisTaylorCMNormalReverse

/-! # The single-place component of a scaled tame transporter -/

noncomputable section

open CategoryTheory NumberField
open scoped TensorProduct
open Langlands.Global Langlands.Global.AdelicFunctoriality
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
local notation "ev" =>
  Pi.evalRingHom (fun l : FinitePlacesAbove K ℓ.1 => CoefficientIntegers l.1) lam
local notation "Λ" U:arg => cmHarrisTameLambdaLattice Kp U ρ ℓ lam
local notation "full" U:arg => harrisLattice ρ ℓ.1 (ordinary U)
local notation "Vfull" => (K ⊗[ℚ] FiniteCompletion ℚ ℓ.1) ⊗[K] W
local notation "Vλ" => FiniteCompletion K lam.1 ⊗[K] W
local notation "m" => harrisCoefficientPrime ℓ.1

/-- The projection of the product Harris lattice onto the lattice at `lam`. -/
def cmHarrisTameLambdaComponent : full U →ₛₗ[ev] (Λ U).carrier where
  toFun x := harrisLatticeComponentEquiv ρ ℓ.1 (ordinary U) x lam
  map_add' x y := by rw [map_add]; rfl
  map_smul' a x := by rw [map_smul]; rfl

omit [IsCMField F] in
/-- Every vector in the single-place lattice lifts to the full lattice. -/
theorem cmHarrisTameLambdaComponent_surjective :
    Function.Surjective (cmHarrisTameLambdaComponent Kp U ρ ℓ lam) := by
  intro x
  classical
  let v : (l : FinitePlacesAbove K ℓ.1) →
      (algebraicCompactCoefficientLattice ρ ℓ.1 l.1 (ordinary U)).action.V :=
    Function.update 0 lam x
  refine ⟨(harrisLatticeComponentEquiv ρ ℓ.1 (ordinary U)).symm v, ?_⟩
  change (harrisLatticeComponentEquiv ρ ℓ.1 (ordinary U)
    ((harrisLatticeComponentEquiv ρ ℓ.1 (ordinary U)).symm v)) lam = x
  simp [v]

variable {V : SmallTameLevel D p} (b : V ⟶ U)
variable {s t : ℕ} (f : (⟨wide V, s⟩ : CMScaledLevel D ρ ℓ.1) ⟶ ⟨wide U, t⟩)
variable (hf : f.hom = Kp.smallProductLevelFunctor.map b)

include hf

omit [IsCMField F] in
/-- At the chosen coefficient place, the full scaled lattice map acts by the
same power of the coefficient prime times the inverse-opposite tame action. -/
theorem cmHarrisTameLambdaComponent_transport (x : full U) :
    ((cmHarrisTameLambdaComponent Kp V ρ ℓ lam
      (cmHarrisLatticeTransport D ρ ℓ.1 f x) : (Λ V).carrier) : Vλ) =
      m ^ (t - s) • tameLambdaAction D ρ ℓ lam b.hom.element
        (cmHarrisTameLambdaComponent Kp U ρ ℓ lam x : Vλ) := by
  change harrisCoefficientEquiv K ℓ.1 W
    (cmHarrisLatticeTransport D ρ ℓ.1 f x : Vfull) lam =
    m ^ (t - s) • tameLambdaAction D ρ ℓ lam b.hom.element
      (harrisCoefficientEquiv K ℓ.1 W x.1 lam)
  rw [cmHarrisLatticeTransport_coe, map_nsmul, Pi.smul_apply, hf,
    ρ.harrisCoefficientEquiv_adelic, ρ.harrisProductAdelic_apply]
  change m ^ (t - s) • ρ.placeAction ℓ.1 lam.1
    (MulOpposite.unop (awayHom (cmPrimeToSplit D p (Fact.out : p.Prime).ne_zero)
      b.hom.element))⁻¹ (harrisCoefficientEquiv K ℓ.1 W x.1 lam) = _
  rw [cmHarrisPlaceAction_awayHom]
  rfl

omit [IsCMField F] in
/-- After the lattice inclusion for the forgetting leg, its weighted reverse
map contributes precisely the extra natural scalar to the single-place action. -/
theorem cmHarrisTameLambdaComponent_weightedTransport
    (hVU : (wide V).obj.subgroup ≤ (wide U).obj.subgroup) (d : ℕ) (x : full U) :
    (cmHarrisTameLambdaComponent Kp U ρ ℓ lam
      (d • harrisLatticeInclusion ρ ℓ.1 (ordinary U) (ordinary V) (inverseOpposite_mono hVU)
        (cmHarrisLatticeTransport D ρ ℓ.1 f x)) : Vλ) =
      (d * m ^ (t - s)) • tameLambdaAction D ρ ℓ lam b.hom.element
        (cmHarrisTameLambdaComponent Kp U ρ ℓ lam x : Vλ) := by
  let y : full V := cmHarrisLatticeTransport D ρ ℓ.1 f x
  let i := harrisLatticeInclusion ρ ℓ.1 (ordinary U) (ordinary V) (inverseOpposite_mono hVU)
  have hy : ((d • i y : full U) : Vfull) = d • (y : Vfull) :=
    (map_nsmul (full U).subtype d (i y)).trans
      (congrArg (fun z : Vfull => d • z)
        (harrisLatticeInclusion_coe ρ ℓ.1 (ordinary U) (ordinary V)
          (inverseOpposite_mono hVU) y))
  change harrisCoefficientEquiv K ℓ.1 W ((d • i y : full U) : Vfull) lam = _
  rw [hy, map_nsmul, Pi.smul_apply, mul_smul]
  exact congrArg (fun y : Vλ => d • y)
    (cmHarrisTameLambdaComponent_transport Kp U ρ ℓ lam b f hf x)

omit [IsCMField F] in
/-- Any exponent admissible for the full transporter to the refined level is
also admissible for the tame transporter as an endomorphism of the base lattice. -/
theorem cmHarrisTameLambdaTransport_preservesLattice
    (hVU : (wide V).obj.subgroup ≤ (wide U).obj.subgroup) (x : (Λ U).carrier) :
    m ^ (t - s) • tameLambdaAction D ρ ℓ lam b.hom.element x.1 ∈ (Λ U).carrier := by
  obtain ⟨y, rfl⟩ := cmHarrisTameLambdaComponent_surjective Kp U ρ ℓ lam x
  have hy := cmHarrisTameLambdaComponent_weightedTransport Kp U ρ ℓ lam b f hf hVU 1 y
  rw [one_nsmul, one_mul] at hy
  rw [← hy]
  exact Subtype.property _

end Langlands.Shimura.CentralSimpleUnitaryData.HarrisKottwitzPrimeLocalTuple
