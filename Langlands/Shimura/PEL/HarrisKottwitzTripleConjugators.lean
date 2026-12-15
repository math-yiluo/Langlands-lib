import Langlands.Shimura.PEL.HarrisKottwitzOrbitRepresentatives
import Langlands.Shimura.PEL.HarrisKottwitzFixedPointFibre

/-! # Conjugators at the Harris correspondence level -/
noncomputable section

open MeasureTheory NumberField Opposite
open Langlands.AbelianScheme Langlands.AbelianScheme.PolarizedFiniteLevel
open Langlands.BaseChange Langlands.Global Langlands.Global.AdelicFunctoriality
open Langlands.GroupScheme Langlands.QuotientIntegration Langlands.TraceFormula
open Langlands.Shimura.CentralSimpleUnitaryData
open Langlands.Shimura.CentralSimpleUnitaryData.HarrisKottwitzPrimeLocalTuple
open Langlands.Shimura.Coefficients Langlands.Shimura.LevelHecke
open Langlands.Shimura.KottwitzDual Langlands.Shimura.KottwitzLocal
open Langlands.Shimura.KottwitzUnramified Langlands.Shimura.KottwitzGlobal
open Langlands.Shimura.PEL.HarrisKottwitz Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel
open Langlands.Shimura.PEL.HarrisPolarizedWeilLevel
open scoped BigOperators ENNReal TensorProduct Langlands.Shimura.KottwitzLocal

set_option autoImplicit false
set_option hygiene false
set_option quotPrecheck false
set_option maxHeartbeats 1000000

namespace Langlands.Shimura.PEL.KottwitzPointCount

set_option backward.isDefEq.respectTransparency.types false
variable {E K A : Type} [Field E] [NumberField E] [IsTotallyReal E]
  [Field K] [NumberField K] [IsTotallyComplex K]
  [Algebra E K] [Algebra.IsQuadraticExtension E K] [Ring A]
  [Algebra E A] [Algebra K A] [IsScalarTower E K A]
  [Algebra ℚ A] [IsScalarTower ℚ E A] [IsScalarTower ℚ K A] [Module.Finite ℚ A]
  {n : ℕ} (D : CentralSimpleUnitaryData E K A n)

local notation "σ" => D.rationalInvolution
variable {D} {p : ℕ} [Fact p.Prime]
  {c : UnramifiedChart D.toSecondKindInvolution (rationalPrimePlace p) n}
  {θ : ℂ →+* PadicAlgCl p} {j : ℕ}
  [IsCMField K] {L : Type} [Field L] [NumberField L] [IsCMField L]
  [Algebra.IsQuadraticExtension ℚ L] [Algebra L K] {τ₀ : L →+* ℂ}
  {C : HarrisSignatureCharts D.toSecondKindInvolution n (harrisCMSection E (algebraMap L K) τ₀)}
  {T : TestDatum.{0, 0, 0, 0} c θ C.hodgeFunction j}

local notation "Gaway" => (σ).PrimeToPoints p

private local instance (M : PadicField.{0} p) : CharZero M.Carrier :=
  Algebra.charZero_of_charZero (Padic p) M.Carrier

variable {t : KottwitzTriple D p T.extension.field.Carrier} {μaway : Measure Gaway}
  {μp : letI := T.extension.localData.topology
    Measure T.ExtensionPoints}
  (I : RegularTripleOrbitalData T t μaway μp)

variable (U : TameLevel D p) (g : Gaway)
local notation "J" => U.inverseOpposite.subgroup

/-- Pairs of frames for the ordinary label `g`, prior to dividing out by
rational centralizer points and the level of the source of the correspondence. -/
abbrev TripleConjugators (T : TestDatum.{0, 0, 0, 0} c θ C.hodgeFunction j)
    (s : KottwitzTriple D p T.extension.field.Carrier) :=
  letI := T.extension.localData.topology
  letI := T.extension.localData.valuativeRel
  letI := T.extension.localData.localField
  HeckeOrbitRepresentative U.inverseOpposite g s.away T.extensionLevel T.representative s.delta T.twist

section
variable (g : TameGroup D p)
/-- The projection from pairs of local frames to the orbit set for the triple. -/
def RegularTripleOrbitalData.orbitOf (x : TripleConjugators U g.unop⁻¹ T t) :
    I.levelOrbits U g := by
  let := T.extension.localData.topology
  let := T.extension.localData.valuativeRel
  let := T.extension.localData.localField
  exact HeckeOrbitRepresentative.toLevelOrbits (finiteOrbitDiagonal_le I.awayEquiv I.atPEquiv)
    (fun k hk => (twist_mem_level_iff T k).mpr hk) x

theorem RegularTripleOrbitalData.surjective_orbitOf : Function.Surjective (I.orbitOf U g) := by
  let := T.extension.localData.topology
  let := T.extension.localData.valuativeRel
  let := T.extension.localData.localField
  exact HeckeOrbitRepresentative.surjective_toLevelOrbits (U := U.inverseOpposite)
    (a := g.unop⁻¹) (V := T.extensionLevel) (b := T.representative)
    (finiteOrbitDiagonal_le I.awayEquiv I.atPEquiv) (fun k hk => (twist_mem_level_iff T k).mpr hk)

theorem RegularTripleOrbitalData.orbitOf_eq_iff (x y : TripleConjugators U g.unop⁻¹ T t) :
    letI := T.extension.localData.topology
    letI := T.extension.localData.valuativeRel
    letI := T.extension.localData.localField
    I.orbitOf U g x = I.orbitOf U g y ↔
    ∃ h : I.diagonal, (h.val.1 * x.pair.1)⁻¹ * y.pair.1 ∈ (U.heckeLevel U g).inverseOpposite.subgroup ∧
      (h.val.2 * x.pair.2)⁻¹ * y.pair.2 ∈ T.extensionSubgroup := by
  let := T.extension.localData.topology
  let := T.extension.localData.valuativeRel
  let := T.extension.localData.localField
  refine (HeckeOrbitRepresentative.toLevelOrbits_eq_iff (finiteOrbitDiagonal_le I.awayEquiv I.atPEquiv)
    (fun k hk => (twist_mem_level_iff T k).mpr hk) x y).trans ?_
  refine exists_congr fun h => ?_
  rw [mem_inverseOpposite_heckeLevel]
  rfl
end

theorem nonempty_tripleConjugators_iff : Nonempty (TripleConjugators U g T t) ↔
    (∃ x : Gaway, x⁻¹ * t.away * x ∈ DoubleCoset.doubleCoset g J J) ∧ HasHodgeTranslate T t.delta := by
  let := T.extension.localData.topology
  let := T.extension.localData.valuativeRel
  let := T.extension.localData.localField
  rw [hasHodgeTranslate_iff]
  constructor
  · rintro ⟨z⟩
    obtain ⟨k, l, he⟩ := (orbitLevelTest_ne_zero_iff _ _ _).mp
      (HeckeFixedAt.support _ _ _ z.fixed)
    exact ⟨⟨z.pair.1, DoubleCoset.mem_doubleCoset.mpr ⟨k.val, k.property, l.val, l.property, he⟩⟩,
      z.pair.2, z.position⟩
  · rintro ⟨⟨x, hx⟩, y, hy⟩
    obtain ⟨k, hk, l, hl, he⟩ := DoubleCoset.mem_doubleCoset.mp hx
    obtain ⟨u, hu⟩ := exists_heckeFixedAt U.inverseOpposite g t.away (x := x)
      ((orbitLevelTest_ne_zero_iff _ _ _).mpr ⟨⟨k, hk⟩, ⟨l, hl⟩, he⟩)
    exact ⟨⟨(x * u.val, y), hu, hy⟩⟩

theorem tripleConjugators_of_equivalent {s : KottwitzTriple D p T.extension.field.Carrier}
    (he : KottwitzTriple.Equivalent (T.extension.frobenius.restrictScalars ℚ) t s)
    (ha : s.away ∈ DoubleCoset.doubleCoset g J J) (hp : HasHodgeTranslate T s.delta) :
    Nonempty (TripleConjugators U g T t) := by
  obtain ⟨u, hu⟩ := isConj_iff.mp he.2.1
  obtain ⟨z, _, hz⟩ := he.2.2
  change z⁻¹ * t.delta * T.twist z = s.delta at hz
  refine (nonempty_tripleConjugators_iff U g).mpr ⟨⟨u⁻¹, by rw [inv_inv, hu]; exact ha⟩, ?_⟩
  obtain ⟨y, hy⟩ := hp
  refine ⟨z * y, ?_⟩
  rw [mul_inv_rev, map_mul, ← mul_assoc, mul_assoc y⁻¹ z⁻¹, mul_assoc y⁻¹, hz]
  exact hy

end Langlands.Shimura.PEL.KottwitzPointCount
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
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
namespace Langlands.Shimura.PEL.KottwitzPointCount
open CrystalPeriod KottwitzGlobal KottwitzLocal KottwitzDual KottwitzUnramified
open LevelHecke
open scoped KottwitzLocal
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

open HarrisKottwitzPrimeLocalTuple.IntegralRepresentation
open private FixedTuple.traitGeometricResidueChar from
  Langlands.Shimura.PEL.HarrisKottwitzTraitVirtualGenuineFrobenius
private local instance : CharP κ p := FixedTuple.traitGeometricResidueChar (v := v)
private local instance : IsAlgClosed κ := by
  let := placeClosedResidueAlgebra v.1
  let := placeClosedResidue_isAlgClosure v.1
  exact IsAlgClosure.isAlgClosed (IsLocalRing.ResidueField (CMIntegralTraitRing v.1))

/-- A geometric fixed point supplies a pair of local conjugators for any
representative of its regular triple class. -/
theorem fixedPoint_tripleConjugators (i : frobeniusRegularEllipticClasses T)
    (hi : fixedPointRegularIndex hU z c hdiv q₀ hq cq wq f hs hf T hm hv Kp he = i) :
    Nonempty (TripleConjugators U g T (tripleRepresentative D C T i.val)) := by
  have heq := (fixedPointRegularIndex_eq_iff hU z c hdiv q₀ hq cq wq f hs hf T hm hv Kp he i).mp hi.symm
  refine tripleConjugators_of_equivalent U g heq ?_ ?_
  · rw [(fixedPointCMData hU z c hdiv q₀ hq cq wq f hs hf T hm hv Kp he).property.2]
    exact (t).traitFramedFrobenius_mem_doubleCoset η₀ hη₀
  · change HasHodgeTranslate T (traitPrimitivePoint t c T hm hv Kp)
    exact traitTestFrame_supported t (VirtualDieudonne.primitiveSource p κ)
      (VirtualDieudonne.primitiveSource_coherentDual p κ).some hm hv Kp T he

end Langlands.Shimura.PEL.KottwitzPointCount
