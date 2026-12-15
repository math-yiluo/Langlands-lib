import Langlands.Shimura.PEL.HarrisKottwitzFibreMeasure
import Langlands.Shimura.PEL.HarrisKottwitzActiveTerms
import Langlands.Shimura.PEL.HarrisKottwitzRelabelWeight

/-! # Reduction of the regular covolume count to geometric fibres -/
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

private theorem assemble {G B : Type*} (s : Finset G) (u v : G → ℂ) (C : ℂ)
    (t : G → B → ℂ) (T : B → ℂ)
    (hs : ∀ g ∈ s, (Function.support (t g)).Finite ∧ v g = C * ∑ᶠ i, t g i)
    (ht : ∀ i, T i = ∑ g ∈ s, u g * t g i) :
    (Function.support T).Finite ∧ (∑ g ∈ s, u g * v g) = C * ∑ᶠ i, T i := by
  classical
  have h : (⋃ g ∈ (s : Set G), Function.support (t g)).Finite :=
    s.finite_toSet.biUnion fun g hg => (hs g hg).1
  let b := h.toFinset
  have hb : ∀ g ∈ s, Function.support (t g) ⊆ b := fun g hg _ hi =>
    h.mem_toFinset.mpr (Set.mem_biUnion hg hi)
  have hT : Function.support T ⊆ b := by
    intro i hi
    by_contra hn
    apply hi
    rw [ht]
    exact Finset.sum_eq_zero fun g hg => mul_eq_zero_of_right _
      (by_contra fun hne => hn (hb g hg hne))
  refine ⟨b.finite_toSet.subset hT, ?_⟩
  rw [finsum_eq_sum_of_support_subset _ hT]
  simp_rw [ht]
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun g hg => ?_
  rw [(hs g hg).2, finsum_eq_sum_of_support_subset _ (hb g hg), ← Finset.mul_sum, mul_left_comm]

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
local notation "κ" => LocalResidueClosure v.1
local notation "Z" => Spec (.of κ)

private local instance : QuasiSeparatedSpace (traitGeometricBase v).obj.left :=
  inferInstanceAs (QuasiSeparatedSpace Z)
variable {m : ℕ}
local notation "σ" => D.rationalInvolution
local notation "J₀" => (CompactOpenLevel.inverseOpposite U).subgroup
variable (hU : TameLevelSufficientlySmall D p U)
variable (c : UnramifiedChart D.toSecondKindInvolution (rationalPrimePlace p) n)
variable (hdiv : D.IsDivision) (q₀ : ℕ) [Fact q₀.Prime] (hq : q₀ ≠ p)
    (cq : UnramifiedChart D.toSecondKindInvolution (rationalPrimePlace q₀) n)
    (wq : FinitePlacesAbove K (rationalPrimePlace q₀))
variable {θ : ℂ →+* PadicAlgCl p}
variable (T : TestDatum.{0, 0, 0, 0} c θ C.hodgeFunction (inertiaDegree v * m / localDegree p θ C.hodgeFunction))
    (hm : 0 < m) (hv : v = harrisPlace p θ C.distinguishedEmbedding)
    (Kp : PrimeLocalHyperspecialLevel D C p Dat) (he : c.level = Kp.level.subgroup)
open MeasureTheory Langlands.GroupScheme
local notation "Kλ" => FiniteCompletion Kcoeff lam.1
local notation "J" => frobeniusRegularEllipticClasses T
local notation "r" => fun i : J => tripleRepresentative D C T i.val
local notation "H" => NumberFieldHasseKernel ℚ D.rationalGroupScheme
variable {μaway : Measure ((σ).PrimeToPoints p)}
  {μp : letI := T.extension.localData.topology
    Measure T.ExtensionPoints}
  (I : ∀ i : J, RegularTripleOrbitalData T ((r) i) μaway μp)
variable {D v ρ ℓ lam RU L} [μaway.IsHaarMeasure]
  (s : Finset ((σ).PrimeToPoints p)) (w : (σ).PrimeToPoints p → Kλ) (ι : Kλ →+* ℂ)
local notation "F" => awayHeckeCombinationTest D U s w ι
local notation "A₀" => activeLabels U s w ι
local notation "x" => fun g : s => MulOpposite.op g.val⁻¹
local notation "W" => fun g : s => CompactOpenLevel.heckeLevel U U ((x) g)
variable (RW : ∀ g : s, IntegralRepresentation Dat P hAway compatibility ((W) g))
  (M : ∀ g : s, PointCountHeckeCoefficients D v ρ ℓ lam RU L ((x) g) (RW g))
  (hs : HasRegularAwaySupportAt D q₀ hq cq wq F)
local notation "a" => fun g : s => traitLevelMap v ((RW g).levelMap
  (CompactOpenLevel.heckeLeft U U ((x) g)) RU)
local notation "b" => fun g : s => traitLevelMap v ((RW g).levelMap
  (CompactOpenLevel.heckeRight U U ((x) g)) RU)
local notation "X" => fun g : s => traitCorrespondenceFixedPoints v ((a) g) ((b) g) m
local notation "tr" => fun g : s => traitFixedPointSum v ((a) g) ((b) g)
  (𝒪 := lam.1.adicCompletionIntegers Kcoeff) Kλ (M g).coefficientMap m / (M g).transportScalar
local notation "hf" g:max hg:max => awayHeckeCombinationTest_ne_zero_on_coset s w ι
  ((mem_activeLabels U s w ι g).mp hg)

/-- The fibre of the regular index at an active label. Activity certifies
that every point of its double coset lies in the regular support. -/
abbrev activeFixedFibre (g : s) (hg : g ∈ A₀) (i : J) :=
  fixedPointRegularFibre (RU := RU) (RW := RW g) hU c hdiv q₀ hq cq wq F hs
    (hf g hg) T hm hv Kp he i

/-- Finiteness and parametrization only on active labels suffice for the
weighted regular count with independent choices of source schemes. -/
theorem regularCount_of_fibreEquiv (hfin : ∀ g ∈ A₀, Finite ((X) g))
    (e : ∀ g : s, ∀ hg : g ∈ A₀, ∀ i : J,
      Nonempty (activeFixedFibre (RU := RU) hU c hdiv q₀ hq cq wq T hm hv Kp he s w ι RW hs g hg i ≃
        regularFibreParameters (g := g.val) (U := U) c T I i)) :
    letI : Algebra Kcoeff ℂ := (ι.comp (algebraMap Kcoeff Kλ)).toAlgebra
    letI := T.extension.localData.topology
    μp.IsHaarMeasure → μaway (U.inverseOpposite.subgroup : Set _) = 1 →
    μp (T.extensionSubgroup : Set _) = 1 →
    let χ := fun z : (σ).similitudes => LinearMap.trace ℂ (ℂ ⊗[Kcoeff] Vcoeff)
      ((D.coefficientRepresentation ρ) ((σ).diagonalPoints ℝ z))
    let term := fun i : J => (I i).term F χ
    (Function.support term).Finite ∧
      ι (∑ g : s, w g.val * (tr) g) = (Nat.card H : ℂ) * ∑ᶠ i, term i := by
  let : Algebra Kcoeff ℂ := (ι.comp (algebraMap Kcoeff Kλ)).toAlgebra
  let := T.extension.localData.topology
  intro hp ha hpvol χ term
  let t := fun (g : s) (i : J) => (I i).term (awayDoubleCosetTest D U ((x) g)) χ
  let u := fun g : s => ι (w g.val)
  let V := fun g : s => ι ((tr) g)
  have h₁ : ∀ g ∈ A₀, (∀ i : J, Finite ((I i).levelOrbits U ((x) g))) ∧
      (Function.support (t g)).Finite ∧ V g = (Nat.card H : ℂ) * ∑ᶠ i, t g i := by
    intro g hg
    let := hfin g hg
    exact regularTrace_of_fibreEquiv hU c hdiv q₀ hq cq wq F hs (hf g hg) T hm hv Kp he I
      (e g hg) (M g) ι hp ha hpvol
  have h₂ : ∀ i, term i = ∑ g ∈ A₀, u g * t g i := fun i =>
    (I i).term_sum_active U hU s w ι χ (fun g hg => (h₁ g hg).1 i) hp ha hpvol
  have hc : ∀ g h : s, F h.val = 0 → g.val ∈ DoubleCoset.doubleCoset h.val J₀ J₀ → V g = V h := by
    intro g h _ hgh
    exact (HeckeRelabel.trace_eq_of_mem (m := m) (M h) (M g) ι hU hgh).symm
  rw [map_sum]
  simp_rw [map_mul]
  rw [sum_activeLabels U s w ι V hc]
  exact assemble A₀ u V (Nat.card H) t term (fun g hg => (h₁ g hg).2) h₂

end Langlands.Shimura.PEL.KottwitzPointCount
