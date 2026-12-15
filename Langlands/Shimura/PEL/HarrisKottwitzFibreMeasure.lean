import Langlands.Shimura.PEL.HarrisKottwitzFixedPointFibre
import Langlands.Shimura.PEL.HarrisKottwitzTripleOrbitCount

/-! # From a parametrization of regular fibres to covolumes -/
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
set_option maxHeartbeats 1600000

namespace Langlands.Shimura.PEL.KottwitzPointCount

open CrystalPeriod KottwitzGlobal KottwitzLocal KottwitzDual KottwitzUnramified
open LevelHecke
open scoped KottwitzLocal
private local instance {p : ℕ} [Fact p.Prime] (J : PadicField.{0} p) : CharZero J.Carrier :=
  Algebra.charZero_of_charZero (Padic p) J.Carrier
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
local notation "a₀" => CompactOpenLevel.heckeLeft U U g₀
local notation "b₀" => CompactOpenLevel.heckeRight U U g₀
local notation "a" => traitLevelMap v (RW.levelMap (a₀) RU)
local notation "b" => traitLevelMap v (RW.levelMap (b₀) RU)
local notation "κ" => LocalResidueClosure v.1
local notation "Z" => Spec (.of κ)

private local instance : QuasiSeparatedSpace (traitGeometricBase v).obj.left :=
  inferInstanceAs (QuasiSeparatedSpace Z)
variable {D v ρ ℓ lam RU L g RW}
variable {m : ℕ}
local notation "σ" => D.rationalInvolution
local notation "J₀" => (CompactOpenLevel.inverseOpposite U).subgroup
variable (hU : TameLevelSufficientlySmall D p U)
variable (c : UnramifiedChart D.toSecondKindInvolution (rationalPrimePlace p) n)
variable (hdiv : D.IsDivision) (q₀ : ℕ) [Fact q₀.Prime] (hq : q₀ ≠ p)
    (cq : UnramifiedChart D.toSecondKindInvolution (rationalPrimePlace q₀) n)
    (wq : FinitePlacesAbove K (rationalPrimePlace q₀)) (f : D.toSecondKindInvolution.rationalInvolution.PrimeToPoints p → ℂ)
    (hs : HasRegularAwaySupportAt D q₀ hq cq wq f) (hf : ∀ x ∈ DoubleCoset.doubleCoset g J₀ J₀, f x ≠ 0)
variable {θ : ℂ →+* PadicAlgCl p}
variable (T : TestDatum.{0, 0, 0, 0} c θ C.hodgeFunction (inertiaDegree v * m / localDegree p θ C.hodgeFunction))
    (hm : 0 < m) (hv : v = harrisPlace p θ C.distinguishedEmbedding)
    (Kp : PrimeLocalHyperspecialLevel D C p Dat) (he : c.level = Kp.level.subgroup)
open MeasureTheory Langlands.GroupScheme
local notation "Kλ" => FiniteCompletion Kcoeff lam.1
local notation "J" => frobeniusRegularEllipticClasses T
local notation "r" => fun i : J => tripleRepresentative D C T i.val
local notation "H" => NumberFieldHasseKernel ℚ D.rationalGroupScheme
local notation "R" => fun i : J => NumberFieldHasseKernel.Relative
  (rationalCentralizer D ((r) i).rational).hom
local notation "X" => traitCorrespondenceFixedPoints v a b m
local notation "Y" => fixedPointRegularFibre (RU := RU) (RW := RW)
  hU c hdiv q₀ hq cq wq f hs hf T hm hv Kp he
variable {μaway : Measure ((σ).PrimeToPoints p)}
  {μp : letI := T.extension.localData.topology
    Measure T.ExtensionPoints}
  (I : ∀ i : J, RegularTripleOrbitalData T ((r) i) μaway μp)
local notation "O" => fun i : J => (I i).levelOrbits U g₀

/-- Parameters for a regular fibre at one label. The orbit already
accounts for the compact level and rational centralizer actions. -/
def regularFibreParameters (i : J) := H × (R) i × (O) i

/-- The orbit set embeds using the trivial classes in both Hasse kernels. -/
def orbitInParameters (i : J) : (O) i ↪ regularFibreParameters (g := g) (U := U) c T I i where
  toFun x := (NumberFieldHasseKernel.trivial,
    ⟨NumberFieldHasseKernel.trivial, NumberFieldHasseKernel.map_trivial _⟩, x)
  inj' _ _ hxy := congrArg (fun z : H × (R) i × (O) i => z.2.2) hxy

variable (e : ∀ i : J, Nonempty ((Y) i ≃ regularFibreParameters (g := g) (U := U) c T I i))
  [Finite X] [μaway.IsHaarMeasure]
  (M : PointCountHeckeCoefficients D v ρ ℓ lam RU L (MulOpposite.op g⁻¹) RW)
  (ι : FiniteCompletion Kcoeff lam.1 →+* ℂ)

include e in
/-- For a single regular label, a fibre parametrization and finiteness of
fixed points imply finiteness of the supported orbit sets, finite support
in the triple index, and the normalized covolume formula. -/
theorem regularTrace_of_fibreEquiv :
    letI : Algebra Kcoeff ℂ := (ι.comp (algebraMap Kcoeff Kλ)).toAlgebra
    letI := T.extension.localData.topology
    μp.IsHaarMeasure → μaway (U.inverseOpposite.subgroup : Set _) = 1 →
    μp (T.extensionSubgroup : Set _) = 1 →
    let χ := fun x : (σ).similitudes => LinearMap.trace ℂ (ℂ ⊗[Kcoeff] Vcoeff)
      ((D.coefficientRepresentation ρ) ((σ).diagonalPoints ℝ x))
    let term := fun i : J => (I i).term (awayDoubleCosetTest D U g₀) χ
    (∀ i, Finite ((O) i)) ∧ (Function.support term).Finite ∧
      ι (traitFixedPointSum v a b (𝒪 := lam.1.adicCompletionIntegers Kcoeff)
        Kλ M.coefficientMap m / M.transportScalar) = (Nat.card H : ℂ) * ∑ᶠ i, term i := by
  let : Algebra Kcoeff ℂ := (ι.comp (algebraMap Kcoeff Kλ)).toAlgebra
  let := T.extension.localData.topology
  intro hp ha hpvol χ term
  let π := fun z : X => fixedPointRegularIndex hU z c hdiv q₀ hq cq wq f hs hf T hm hv Kp he
  let j := fun i : J => (orbitInParameters (g := g) (U := U) c T I i).trans
    (Classical.choice (e i)).symm.toEmbedding
  have hfin : ∀ i, Finite ((O) i) := fun i => Finite.of_injective _ (j i).injective
  have hterm : ∀ i : J, term i = (relativeHasseMultiplicity D ((r) i).rational : ℂ) *
      (Nat.card ((O) i) : ℂ) * χ ((r) i).rational := by
    intro i
    let := hfin i
    exact (I i).term_eq_card_levelOrbits U hU g₀ χ hp ha hpvol
  refine ⟨hfin, (Set.finite_range π).subset ?_, ?_⟩
  · intro i hi
    by_contra hn
    have : IsEmpty ((O) i) := ⟨fun x => hn ⟨(j i x).val, (j i x).property⟩⟩
    exact hi (by rw [hterm, Nat.card_eq_zero.mpr (Or.inl this), Nat.cast_zero, mul_zero, zero_mul])
  · rw [(fixedPointSum_eq_fibreCard hU c hdiv q₀ hq cq wq f hs hf T hm hv Kp he M ι).2,
      mul_finsum]
    refine finsum_congr fun i => ?_
    change (Nat.card ((Y) i) : ℂ) * χ ((r) i).rational = _
    rw [Nat.card_congr (Classical.choice (e i)), hterm]
    unfold regularFibreParameters relativeHasseMultiplicity
    simp only [Nat.card_prod, Nat.cast_mul, mul_assoc]

end Langlands.Shimura.PEL.KottwitzPointCount
