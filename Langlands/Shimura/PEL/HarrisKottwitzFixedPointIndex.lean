import Langlands.Shimura.PEL.HarrisKottwitzTraitLocalWeight
import Langlands.Shimura.PEL.HarrisKottwitzTraitIndex

/-! # Indexing geometric fixed points on a supported away double coset -/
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
set_option maxHeartbeats 450000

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

omit [IsCMField K] [IsScalarTower E K A] [IsScalarTower ℚ K A] [Fact p.Prime] in
/-- The combined coefficient, including repetitions, is constant on a double coset. -/
theorem awayHeckeCombinationTest_eq_of_mem {k : Type} [Field k]
    (s : Finset ((σ).PrimeToPoints p)) (w : (σ).PrimeToPoints p → k) (ι : k →+* ℂ)
    {x : (σ).PrimeToPoints p} (hx : x ∈ DoubleCoset.doubleCoset g J₀ J₀) :
    awayHeckeCombinationTest D U s w ι x = awayHeckeCombinationTest D U s w ι g := by
  obtain ⟨l, hl, r, hr, rfl⟩ := DoubleCoset.mem_doubleCoset.mp hx
  let H := levelHeckeCombination (CompactOpenLevel.inverseOpposite U) k s w
  have hq : ((l * g : (σ).PrimeToPoints p) : _ ⧸ J₀) = (l * g * r : (σ).PrimeToPoints p) :=
    QuotientGroup.eq.mpr (by rw [inv_mul_cancel_left]; exact hr)
  have he := congrArg (fun z : (σ).PrimeToPoints p ⧸ J₀ →₀ k => z (g : _ ⧸ J₀))
    (H.property ⟨l⁻¹, (J₀).inv_mem hl⟩)
  change Induction.permutation k _ ((σ).PrimeToPoints p ⧸ J₀) k l⁻¹ H.val (g : _ ⧸ J₀) =
    H.val (g : _ ⧸ J₀) at he
  rw [Induction.permutation_apply, inv_inv, MulAction.Quotient.smul_mk, smul_eq_mul] at he
  change ι (H.val ((l * g * r : (σ).PrimeToPoints p) : _ ⧸ J₀)) = ι (H.val (g : _ ⧸ J₀))
  rw [← hq]
  exact congrArg ι he

omit [IsCMField K] [IsScalarTower E K A] [IsScalarTower ℚ K A] [Fact p.Prime] in
theorem awayHeckeCombinationTest_ne_zero_on_coset {k : Type} [Field k]
    (s : Finset ((σ).PrimeToPoints p)) (w : (σ).PrimeToPoints p → k) (ι : k →+* ℂ)
    (hg : awayHeckeCombinationTest D U s w ι g ≠ 0) :
    ∀ x ∈ DoubleCoset.doubleCoset g J₀ J₀, awayHeckeCombinationTest D U s w ι x ≠ 0 :=
  fun _ hx => (awayHeckeCombinationTest_eq_of_mem s w ι hx).trans_ne hg

variable (hU : TameLevelSufficientlySmall D p U) (z : traitCorrespondenceFixedPoints v a b m)
variable (c : UnramifiedChart D.toSecondKindInvolution (rationalPrimePlace p) n)
variable (hdiv : D.IsDivision) (q₀ : ℕ) [Fact q₀.Prime] (hq : q₀ ≠ p)
    (cq : UnramifiedChart D.toSecondKindInvolution (rationalPrimePlace q₀) n)
    (wq : FinitePlacesAbove K (rationalPrimePlace q₀)) (f : D.toSecondKindInvolution.rationalInvolution.PrimeToPoints p → ℂ)
    (hs : HasRegularAwaySupportAt D q₀ hq cq wq f) (hf : ∀ x ∈ DoubleCoset.doubleCoset g J₀ J₀, f x ≠ 0)
variable {θ : ℂ →+* PadicAlgCl p}
variable (T : TestDatum.{0, 0, 0, 0} c θ C.hodgeFunction (inertiaDegree v * m / localDegree p θ C.hodgeFunction))
    (hm : 0 < m) (hv : v = harrisPlace p θ C.distinguishedEmbedding)
    (Kp : PrimeLocalHyperspecialLevel D C p Dat) (he : c.level = Kp.level.subgroup)
local notation "t" => IntegralRepresentation.traitVirtualTuple v RW RU a₀ b₀ m hU z
local notation "H₀" => (t).representative.level.represented (IntegralRepresentation.traitAwayPoint v)
local notation "η₀" => (H₀).choose
local notation "hη₀" => (H₀).choose_spec
local notation "hδ" => hf _ ((t).traitFramedFrobenius_mem_doubleCoset η₀ hη₀)

/-- Retain admissibility and the identification of the away component
alongside the CM triple in the chosen frames. -/
def fixedPointCMData : {s : KottwitzTriple D p T.extension.field.Carrier //
    VirtualAdmissible T.extension C T.geometric s ∧
    s.away = (t).traitFramedFrobenius η₀ hη₀} :=
  ⟨_, traitPrimitive_admissible t η₀ hη₀ c hdiv q₀ hq cq wq f hs hδ T hm hv Kp he, rfl⟩

local notation "cmData" => fixedPointCMData hU z c hdiv q₀ hq cq wq f hs hf T hm hv Kp he
local notation "s₀" => (cmData).val
local notation "hadm" => (cmData).property.1

/-- The regular elliptic index of the chosen CM triple. -/
def fixedPointRegularIndex : frobeniusRegularEllipticClasses T :=
  (hadm).index (T := T) hdiv

local notation "idx" => fixedPointRegularIndex hU z c hdiv q₀ hq cq wq f hs hf T hm hv Kp he

theorem fixedPointRegularIndex_eq_iff (i : frobeniusRegularEllipticClasses T) :
    i = idx ↔
    KottwitzTriple.Equivalent (T.extension.frobenius.restrictScalars ℚ)
      (tripleRepresentative D C T i.val) s₀ :=
  (hadm).eq_index_iff (T := T) hdiv i

variable (M : PointCountHeckeCoefficients D v ρ ℓ lam RU L (MulOpposite.op g⁻¹) RW)
  (ι : FiniteCompletion Kcoeff lam.1 →+* ℂ)
local notation "Kλ" => FiniteCompletion Kcoeff lam.1

/-- On a fibre of the index map the normalized local weight is constant. -/
theorem fixedPointRegularIndex_character (i : frobeniusRegularEllipticClasses T)
    (hi : i = idx) :
    letI : Algebra Kcoeff ℂ := (ι.comp (algebraMap Kcoeff Kλ)).toAlgebra
    ι (M.traitLocalWeight z) = LinearMap.trace ℂ (ℂ ⊗[Kcoeff] Vcoeff)
      ((D.coefficientRepresentation ρ)
        ((σ).diagonalPoints ℝ (tripleRepresentative D C T i.val).rational)) := by
  have heq := (fixedPointRegularIndex_eq_iff hU z c hdiv q₀ hq cq wq f hs hf T hm hv Kp he i).mp hi
  have haway := heq.2.1
  rw [(cmData).property.2] at haway
  exact M.traitLocalWeight_character t η₀ hη₀ ι
    (tripleRepresentative D C T i.val) i.val.out.property.2.1 haway

/-- Evaluate a normalized correspondence trace by the rational components
of its regular triple classes. -/
theorem fixedPointSum_eq_regularIndex :
    letI : Algebra Kcoeff ℂ := (ι.comp (algebraMap Kcoeff Kλ)).toAlgebra
    ι (traitFixedPointSum v a b (𝒪 := lam.1.adicCompletionIntegers Kcoeff)
      Kλ M.coefficientMap m / M.transportScalar) =
      ∑ᶠ z : traitCorrespondenceFixedPoints v a b m,
        LinearMap.trace ℂ (ℂ ⊗[Kcoeff] Vcoeff) ((D.coefficientRepresentation ρ)
          ((σ).diagonalPoints ℝ (tripleRepresentative D C T
            (fixedPointRegularIndex hU z c hdiv q₀ hq cq wq f hs hf T hm hv Kp he).val).rational)) := by
  let : Algebra Kcoeff ℂ := (ι.comp (algebraMap Kcoeff Kλ)).toAlgebra
  rw [M.traitFixedPointSum_eq_localWeight ι m]
  apply finsum_congr
  intro z
  exact fixedPointRegularIndex_character hU z c hdiv q₀ hq cq wq f hs hf T hm hv Kp he M ι _ rfl

end Langlands.Shimura.PEL.KottwitzPointCount
