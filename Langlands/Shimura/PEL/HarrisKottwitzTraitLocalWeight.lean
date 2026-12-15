import Langlands.Shimura.PEL.HarrisKottwitzCoefficientPointTrace
import Langlands.Shimura.PEL.HarrisKottwitzTraitFixedPointTrace
import Langlands.Shimura.PEL.HarrisKottwitzTraitVirtualWeil
import Langlands.Shimura.PEL.HarrisKottwitzTriples

/-! # The normalized local weight at a matching triple -/
noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits NumberField Opposite
open Langlands.AbelianScheme Langlands.AbelianScheme.PolarizedFiniteLevel
open Langlands.Cohomology.EtaleSmoothProperInertia Langlands.GaloisRepresentation
open Langlands.Geometry Langlands.Geometry.EtaleDerivedSections Langlands.Geometry.EtaleInverseImage
open Langlands.Geometry.EtaleFrobeniusCorrespondenceLefschetz
open Langlands.Global Langlands.Global.AdelicFunctoriality
open Langlands.Shimura.CentralSimpleUnitaryData
open Langlands.Shimura.CentralSimpleUnitaryData.HarrisKottwitzPrimeLocalTuple
open Langlands.Shimura.Coefficients Langlands.Coefficients.AdicSystem
open Langlands.Shimura.PEL.HarrisKottwitz Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel
open scoped TensorProduct

set_option autoImplicit false
set_option hygiene false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1000000

namespace Langlands.Shimura.PEL.KottwitzPointCount
open private pointValue_injective from
  Langlands.Shimura.PEL.HarrisKottwitzTameRefinementFibres
variable {E K A : Type} [Field E] [NumberField E] [IsTotallyReal E]
  [Field K] [NumberField K] [IsTotallyComplex K] [IsCMField K]
  [Algebra E K] [Algebra.IsQuadraticExtension E K] [Ring A]
  [Algebra E A] [Algebra K A] [IsScalarTower E K A]
  [Algebra ℚ A] [IsScalarTower ℚ E A] [IsScalarTower ℚ K A] [Module.Finite ℚ A]
  {n : ℕ} (D : CentralSimpleUnitaryData E K A n)
  {F₀ : Type} [Field F₀] [NumberField F₀] [IsCMField F₀]
  [Algebra.IsQuadraticExtension ℚ F₀] [Algebra F₀ K] {τ₀ : F₀ →+* ℂ}
  {C : HarrisSignatureCharts D.toSecondKindInvolution n
    (harrisCMSection E (algebraMap F₀ K) τ₀)}
  {p : ℕ} [Fact p.Prime] (v : FinitePlacesAbove K (rationalPrimePlace p))
  {Dat : HarrisKottwitzPrimeLocalDatum D C p}
  {P : Prerequisites.{0}} {compatibility : RelativeFiniteWeilTransitionStatement.{0}}
  {h : RationalProfiniteIntegerAdeleComparison}
  {hAway : PrimeToRationalProfiniteIntegerAdeleComparison h p}
  {Kcoeff : Type} [Field Kcoeff] [NumberField Kcoeff]
  {Vcoeff : Type} [AddCommGroup Vcoeff] [Module Kcoeff Vcoeff] [Module.Finite Kcoeff Vcoeff]
  (ρ : (D.rationalInvolution.baseChange Kcoeff).AlgebraicRepresentation Vcoeff)
  (ℓ : PrimeToFinitePlace p) (lam : FinitePlacesAbove Kcoeff ℓ.1)
  {U : TameLevel D p} (RU : IntegralRepresentation Dat P hAway compatibility U)
  (L : PointCountLevelCoefficients D (F₀ := F₀) (C := C) (Dat := Dat) v ρ ℓ lam RU)
  (g : D.rationalInvolution.PrimeToPoints p)
local notation "g₀" => MulOpposite.op g⁻¹
variable (RW : IntegralRepresentation Dat P hAway compatibility (CompactOpenLevel.heckeLevel U U (MulOpposite.op g⁻¹)))
  (M : PointCountHeckeCoefficients D v ρ ℓ lam RU L (MulOpposite.op g⁻¹) RW)
local notation "a₀" => CompactOpenLevel.heckeLeft U U g₀
local notation "b₀" => CompactOpenLevel.heckeRight U U g₀
local notation "a" => traitLevelMap v (RW.levelMap (a₀) RU)
local notation "b" => traitLevelMap v (RW.levelMap (b₀) RU)
local notation "B" => PrimeToFiniteAdeles p ⊗[ℚ] A
local notation "κ" => LocalResidueClosure v.1
local notation "Z" => Spec (.of κ)

private local instance : QuasiSeparatedSpace (traitGeometricBase v).obj.left :=
  inferInstanceAs (QuasiSeparatedSpace Z)
variable {D v ρ ℓ lam RU L g RW}
variable {m : ℕ} {z : traitCorrespondenceFixedPoints v a b m}
  (t : IntegralRepresentation.FixedTuple RW (a₀) (b₀) (traitGeometricFrobenius v m)
    (traitFixedPointHomEquiv v (RW.levelMap (a₀) RU) (RW.levelMap (b₀) RU) m z).1)

local notation "Kλ" => FiniteCompletion Kcoeff lam.1
local notation "Vλ" => Kλ ⊗[Kcoeff] Vcoeff
private local instance : IsAlgClosed κ := by
  let := placeClosedResidueAlgebra v.1
  let := placeClosedResidue_isAlgClosure v.1
  exact IsAlgClosure.isAlgClosed (IsLocalRing.ResidueField (CMIntegralTraitRing v.1))

variable (η : t.representative.tuple.AwayFrame hAway compatibility (IntegralRepresentation.traitAwayPoint v))
  (hη : t.representative.level.orbit (IntegralRepresentation.traitAwayPoint v) =
    TameOrbit.mk _ (fun x => η.1 x))
local notation "σ" => D.rationalInvolution
local notation "δ" => t.traitFramedFrobenius η hη
local notation "φ" => (FiniteExtension.completionMap ℓ.1 lam.1).toRatAlgHom

/-- The normalized summand in the trace over the geometric fixed points. -/
def PointCountHeckeCoefficients.traitLocalWeight
    (y : traitCorrespondenceFixedPoints v a b m) : Kλ :=
  lambdaTrace Kλ (traitFixedPointOperator v a b M.coefficientMap m y) / M.transportScalar

omit [IsCMField K] [Module.Finite Kcoeff Vcoeff] in
/-- Read the summand on the ordinary away Frobenius in the chosen frame. -/
theorem PointCountHeckeCoefficients.traitLocalWeight_eq :
    M.traitLocalWeight z = LinearMap.trace Kλ (Vλ)
      (ρ.actVia φ (DefiniteForms.primeToLocalMap σ p ℓ δ)).toLinearMap := by
  obtain ⟨u, hu, he⟩ := M.exists_fixedPointTrace_eq t η hη
  have hh := (hu 1).symm.trans (t.traitFramedFrobenius_apply η hη 1)
  have hv : ((g₀ * u.1)⁻¹).unop = δ := by
    apply MulOpposite.op_injective
    apply pointValue_injective (D := D) (p := p)
    change (((g₀ * u.1)⁻¹).unop.val.1 : B) = ((δ).val.1 : B)
    apply η.1.injective
    simpa only [one_mul] using hh
  rw [← hv]
  exact he

variable (ι : FiniteCompletion Kcoeff lam.1 →+* ℂ)
  {J : Type} [Field J] [Algebra ℚ J] (s : KottwitzTriple D p J)

omit [IsCMField K] in
/-- The embedded weight is the complex character at any matching triple
whose away entry is conjugate to the framed element. -/
theorem PointCountHeckeCoefficients.traitLocalWeight_character
    (hs : s.HasMatchingAwayComponents) (ha : IsConj s.away δ) :
    letI : Algebra Kcoeff ℂ := (ι.comp (algebraMap Kcoeff Kλ)).toAlgebra
    ι (M.traitLocalWeight z) = LinearMap.trace ℂ (ℂ ⊗[Kcoeff] Vcoeff)
      ((D.coefficientRepresentation ρ) ((σ).diagonalPoints ℝ s.rational)) := by
  let : Algebra Kcoeff ℂ := (ι.comp (algebraMap Kcoeff Kλ)).toAlgebra
  let : Algebra Kλ ℂ := ι.toAlgebra
  let : IsScalarTower Kcoeff Kλ ℂ := IsScalarTower.of_algebraMap_eq fun _ => rfl
  let aℓ := IsScalarTower.toAlgHom ℚ (FiniteCompletion ℚ ℓ.1) (AlgebraicClosure (FiniteCompletion ℚ ℓ.1))
  have he := (hs ℓ).trans (((σ).pointsMap aℓ).map_isConj
    ((DefiniteForms.primeToLocalMap σ p ℓ).map_isConj ha))
  rw [M.traitLocalWeight_eq t η hη]
  refine (ρ.trace_actVia_matching (T := ℂ) φ _ s.rational he).trans ?_
  change _ = ρ.pointTrace ((σ).pointsMap ((Algebra.ofId ℝ ℂ).restrictScalars ℚ)
    ((σ).diagonalPoints ℝ s.rational))
  rw [AlgebraInvolution.pointsMap_diagonalPoints]

omit [IsCMField K] [Module.Finite Kcoeff Vcoeff] in
/-- Distribute the transport normalization and coefficient embedding
through the fixed point sum. -/
theorem PointCountHeckeCoefficients.traitFixedPointSum_eq_localWeight (j : ℕ) :
    ι (traitFixedPointSum v a b (𝒪 := lam.1.adicCompletionIntegers Kcoeff)
      Kλ M.coefficientMap j / M.transportScalar) =
      ∑ᶠ y : traitCorrespondenceFixedPoints v a b j, ι (M.traitLocalWeight y) := by
  change ι ((∑ᶠ y : traitCorrespondenceFixedPoints v a b j,
    lambdaTrace Kλ (traitFixedPointOperator v a b M.coefficientMap j y)) / M.transportScalar) = _
  rw [div_eq_mul_inv, finsum_mul]
  exact ι.toAddMonoidHom.map_finsum_of_injective ι.injective _

end Langlands.Shimura.PEL.KottwitzPointCount
