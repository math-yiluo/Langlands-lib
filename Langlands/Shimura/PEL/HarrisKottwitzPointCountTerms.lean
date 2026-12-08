import Langlands.GroupScheme.Rational.NumberFieldHasseKernel
import Langlands.Shimura.PEL.HarrisKottwitzGenericFibre
import Langlands.Shimura.PEL.HarrisKottwitzPointCountMeasures
import Langlands.Shimura.PEL.HarrisKottwitzRationalCentralizer
import Langlands.Shimura.PEL.HarrisKottwitzRealTests
import Langlands.Shimura.PEL.HarrisKottwitzTripleLocal
import Langlands.Shimura.PEL.HarrisTaylorCMKottwitzIsolatingHeckeFunction
import Langlands.Shimura.Unitary.KottwitzStableOrbitalMatching

/-! # Terms in the Harris Kottwitz point count -/

noncomputable section

open AlgebraicGeometry CategoryTheory Filter MeasureTheory NumberField
open Langlands.BaseChange Langlands.Global Langlands.GroupScheme Langlands.QuotientIntegration
open Langlands.GroupScheme.GaloisPointComparison Langlands.TraceFormula
open Langlands.Shimura.CentralSimpleUnitaryData.HarrisKottwitzPrimeLocalTuple
open Langlands.Shimura.KottwitzLocal Langlands.Shimura.KottwitzUnramified
open Langlands.Shimura.LevelHecke Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel
open scoped BigOperators ENNReal NNReal TensorProduct CategoryTheory.MonObj

set_option autoImplicit false
set_option quotPrecheck false

namespace Langlands.Shimura.PEL.KottwitzPointCount

attribute [local instance high] leftQuotientMeasurableSpace
attribute [local instance] leftQuotient_borelSpace
open scoped Langlands.Shimura.KottwitzLocal

/-- A quasi-split inner form with its adjoint action. The difference of split
ranks gives the Kottwitz sign of a nonarchimedean centralizer. -/
structure FiniteCentralizerSignData {k : Type} [Field k]
    (I : GroupScheme (Spec (CommRingCat.of k))) where
  group : GroupScheme (Spec (CommRingCat.of k))
  quasiSplit : GroupScheme.IsQuasiSplit group
  adjoint : GroupScheme (Spec (CommRingCat.of k))
  quotient : group ⟶ adjoint
  quotient_spec : GroupScheme.RelativeRoot.IsFppfQuotient (GroupScheme.center group) quotient
  action : GroupScheme.AutomorphicAction adjoint group
  action_spec : action.restrict quotient = GroupScheme.AutomorphicAction.conjugation (𝟙 group)
  inner : action.IsEtaleInnerForm I

/-- The sign `e(I)` at a finite place. -/
def FiniteCentralizerSignData.sign {k : Type} [Field k]
    {I : GroupScheme (Spec (CommRingCat.of k))} (Q : FiniteCentralizerSignData I) : ℂ :=
  (-1 : ℂ) ^ (((GroupScheme.splitRank Q.group).toNat : ℤ) - (GroupScheme.splitRank I).toNat)

variable {E K A : Type} [Field E] [NumberField E] [IsTotallyReal E]
  [Field K] [NumberField K] [IsTotallyComplex K]
  [Algebra E K] [Algebra.IsQuadraticExtension E K] [Ring A] [Algebra K A] [Algebra E A]
  [IsScalarTower E K A] [Algebra ℚ A] [IsScalarTower ℚ E A] [IsScalarTower ℚ K A]
  [Module.Finite ℚ A]
  {n : ℕ} (D : CentralSimpleUnitaryData E K A n)
  {Φ : (E →+* ℝ) → (K →+* ℂ)} (C : HarrisSignatureCharts D.toSecondKindInvolution n Φ)
  {p : ℕ} [Fact p.Prime] {c : UnramifiedChart D.toSecondKindInvolution (rationalPrimePlace p) n}
  {θ : ℂ →+* PadicAlgCl p} {j : ℕ}
  (T : TestDatum.{0, 0, 0, 0} c θ C.hodgeFunction j)

local notation "σ" => D.toSecondKindInvolution.rationalInvolution
local notation "Gaway" => (σ).PrimeToPoints p

private local instance (M : PadicField.{0} p) : CharZero M.Carrier :=
  Algebra.charZero_of_charZero (Padic p) M.Carrier

/-- The ordinary test function for the correspondence with right level
translation by `g`. The inverse in `Kg⁻¹K` is the convention of Kottwitz's count. -/
def awayDoubleCosetTest (U : TameLevel D p) (g : TameGroup D p) : Gaway → ℂ :=
  complexHeckeFunction (LevelHecke.doubleCoset (CompactOpenLevel.inverseOpposite U) g.unop⁻¹)

/-- The complex-valued away test of a finite Hecke combination at the tame level. -/
def awayHeckeCombinationTest {k : Type} [Field k] (U : TameLevel D p)
    (s : Finset Gaway) (weights : Gaway → k) (embed : k →+* ℂ) (x : Gaway) : ℂ :=
  let K := CompactOpenLevel.inverseOpposite U
  embed ((levelHeckeCombination K k s weights).1 (x : Gaway ⧸ K.subgroup))

omit [IsScalarTower E K A] [IsScalarTower ℚ K A] [Fact p.Prime] in
/-- In the ordinary group, the weight at `g` multiplies the test for the Hecke
correspondence with transporter `op g⁻¹` in the frame group. -/
theorem awayHeckeCombinationTest_apply {k : Type} [Field k] (U : TameLevel D p)
    (s : Finset Gaway) (weights : Gaway → k) (embed : k →+* ℂ) (x : Gaway) :
    awayHeckeCombinationTest D U s weights embed x =
      ∑ g ∈ s, embed (weights g) * awayDoubleCosetTest D U (MulOpposite.op g⁻¹) x := by
  classical
  let K := CompactOpenLevel.inverseOpposite U
  let q : Gaway ⧸ K.subgroup := x
  let ev : LevelHeckeAlgebra k K.subgroup →ₗ[k] k :=
    (Finsupp.lapply q).comp ((fixedVectors (permRep k K.subgroup) K.subgroup).subtype.comp
      (LevelHeckeAlgebra.ofHeckeSpace K.subgroup).symm.toLinearMap)
  change embed (ev (levelHeckeCombination K k s weights)) = _
  rw [levelHeckeCombination, map_sum, map_sum]
  refine Finset.sum_congr rfl fun g _ => ?_
  rw [map_smul, Algebra.algebraMap_self_apply, smul_eq_mul, map_mul]
  congr 1
  change embed ((heckeElement k K K g : _ →₀ k) q) =
    ((heckeElement ℚ K K g : _ →₀ ℚ) q : ℂ)
  simp only [heckeElement_apply]
  split_ifs <;> simp

/-- A representative of the elliptic triple class for the given Frobenius
extension. The choice of one representative for each class realizes the sum in (5.1). -/
def tripleRepresentative (a : frobeniusEllipticClasses T) :
    KottwitzTriple D p T.extension.field.Carrier :=
  a.out.val

/-- The ordinary centralizer of the component of the away entry at `v`. -/
def awayCentralizerModel (x : Gaway) (v : PrimeToFinitePlace p) :
    GroupScheme (Spec (CommRingCat.of (FiniteCompletion ℚ v.1))) :=
  let G := D.rationalGroupScheme
  let xv := (baseChangeCoeffEquiv ℚ (FiniteCompletion ℚ v.1) G).symm
    ((D.rationalAffinePointsEquiv (CommAlgCat.of ℚ (FiniteCompletion ℚ v.1))).symm
      (DefiniteForms.primeToLocalMap σ p v x))
  (SubgroupFunctor.ClosedRepresentative.ofIsClosedRepresentable
    ((baseChanged ℚ (FiniteCompletion ℚ v.1) G).pointCentralizer_isClosedRepresentable xv)).group

variable {D C}

local notation "LocalPoint" => LocalPoints D.toSecondKindInvolution (rationalPrimePlace p)

/-- Centralizer measures and local signs attached to a triple. The real measure
is on the compact inner form modulo the positive split centre. -/
structure TripleOrbitalData (t : KottwitzTriple D p T.extension.field.Carrier)
    (μaway : Measure Gaway)
    (μp : letI := T.extension.localData.topology
      Measure T.ExtensionPoints) where
  away : RegularOrbitalMeasures (MonoidHom.id Gaway) μaway {t.away}
  atP : letI := T.extension.localData.topology
    letI := T.extension.localData.valuativeRel
    letI := T.extension.localData.localField
    RegularOrbitalMeasures T.twist μp {t.delta}
  tangent : CentralizerTangentVolume ((σ).diagonalPoints (BaseField p) t.rational : LocalPoint)
  tangent_spec : letI := T.extension.localData.topology
    letI := T.extension.localData.valuativeRel
    letI := T.extension.localData.localField
    tangent.AssociatedTwistedHaar T t.delta (atP.centralizer ⟨t.delta, Set.mem_singleton _⟩)
  awaySigns : ∀ v, FiniteCentralizerSignData (awayCentralizerModel D t.away v)
  awaySigns_finite : {v | (awaySigns v).sign ≠ 1}.Finite
  atPModel : letI := T.extensionAlgebra
    letI := T.extensionScalarTower
    CentralizerModel T.extensionFrobenius t.delta
  quasiSplitAtP : QuasiSplitCentralizer p
  innerAtP : letI := T.extensionAlgebra
    letI := T.extensionScalarTower
    quasiSplitAtP.action.IsEtaleInnerForm atPModel.group
  realDensity : ℝ
  realDensity_pos : 0 < realDensity
  real : KottwitzReal.CompactFormMeasure D C ((σ).diagonalPoints ℝ t.rational) realDensity

variable {T}
  {μp : letI := T.extension.localData.topology
    Measure T.ExtensionPoints}
  {t : KottwitzTriple D p T.extension.field.Carrier}

private abbrev awayEntryAt (v : PrimeToFinitePlace p) :=
  DefiniteForms.primeToLocalMap σ p v t.away

private abbrev LocalAwayCentralizer (v : PrimeToFinitePlace p) :=
  twistedCentralizer (MonoidHom.id _) (awayEntryAt (t := t) v)

private def awayCentralizerComponent (v : PrimeToFinitePlace p) :
    twistedCentralizer (MonoidHom.id Gaway) t.away → LocalAwayCentralizer (t := t) v :=
  fun x => ⟨DefiniteForms.primeToLocalMap σ p v x.val, by
    rw [mem_twistedCentralizer]
    have hx := (mem_twistedCentralizer (MonoidHom.id Gaway) t.away x.val).mp x.property
    simpa only [MonoidHom.id_apply, map_mul, map_inv] using
      congrArg (DefiniteForms.primeToLocalMap σ p v) hx⟩

/-- The away density product, the transported twisted density and the quotient
density at infinity give the Tamagawa normalization of the triple. The two
finite scaling constants cancel in the real density. -/
def TripleOrbitalData.UsesTamagawaMeasures {μaway : Measure Gaway}
    (M : TripleOrbitalData T t μaway μp) (hD : D.IsDivision) : Prop :=
  let artin := centralizerArtinFactors D hD t.rational
  let H := ↥(twistedCentralizer (MonoidHom.id Gaway) t.away)
  let diAway := M.away.centralizer ⟨t.away, Set.mem_singleton _⟩
  ∃ (sAway sP : ℝ≥0)
    (U₀ : ∀ v : PrimeToFinitePlace p, Set (LocalAwayCentralizer (t := t) v))
    (localHaar : ∀ v : PrimeToFinitePlace p, Measure (LocalAwayCentralizer (t := t) v)),
    0 < sAway ∧ 0 < sP ∧ 0 < artin.2 ∧
    (∀ v, (localHaar v).IsHaarMeasure ∧
      HasFiniteTraceDensity D v.1 (awayEntryAt (t := t) v) Subtype.val (localHaar v)) ∧
    (∀ v, IsCompact (U₀ v) ∧ IsOpen (U₀ v)) ∧
    (let base := {x : H | ∀ v, awayCentralizerComponent v x ∈ U₀ v}
     IsCompact base ∧ IsOpen base ∧ diAway base ≠ 0) ∧
    (∀ (U : ∀ v, Set (LocalAwayCentralizer (t := t) v)),
      (∀ v, IsCompact (U v) ∧ IsOpen (U v)) →
      (∀ᶠ v in cofinite, U v = U₀ v) →
      let box := {x : H | ∀ v, awayCentralizerComponent v x ∈ U v}
      IsCompact box → IsOpen box →
      ∃ vol : ℝ≥0, HasProd (fun v => artin.1 v.1 * (localHaar v (U v)).toNNReal) vol ∧
        diAway box = ((sAway * vol / artin.2 : ℝ≥0) : ℝ≥0∞)) ∧
    M.tangent.scale = sP * artin.1 (rationalPrimePlace p) *
      finiteTraceDensity D (rationalPrimePlace p) M.tangent.basis ∧
    M.realDensity = traceDensityModuloSplitCentre D / (sAway.toReal * sP.toReal)

/-- The product of the away, twisted and compact real signs. -/
def TripleOrbitalData.sign {μaway : Measure Gaway} (M : TripleOrbitalData T t μaway μp) : ℂ :=
  letI := T.extensionAlgebra
  letI := T.extensionScalarTower
  (∏ᶠ v, (M.awaySigns v).sign) *
    centralizerSign (p := p) M.quasiSplitAtP M.atPModel.group M.innerAtP *
    KottwitzReal.compactFormSign D C ((σ).diagonalPoints ℝ t.rational)

/-- The archimedean volume `vol(A_G(ℝ)⁰ \ I(∞)(ℝ))`. -/
def TripleOrbitalData.realVolume {μaway : Measure Gaway} (M : TripleOrbitalData T t μaway μp) : ℝ :=
  (M.real.measure Set.univ).toReal

/-- The product of the local signs, orbital integrals and coefficient
character, divided by the real centralizer volume. -/
def TripleOrbitalData.term {μaway : Measure Gaway} (M : TripleOrbitalData T t μaway μp)
    (h : Gaway → ℂ) (character : (σ).similitudes → ℂ) : ℂ :=
  letI := T.extension.localData.topology
  letI := T.extension.localData.valuativeRel
  letI := T.extension.localData.localField
  M.sign * orbitalIntegral t.away (M.away.quotient ⟨t.away, Set.mem_singleton _⟩) h *
    twistedOrbitalIntegral T.twist t.delta (M.atP.quotient ⟨t.delta, Set.mem_singleton _⟩)
      (complexHeckeFunction T.phi) *
    character t.rational * (M.realVolume : ℂ)⁻¹

end Langlands.Shimura.PEL.KottwitzPointCount
