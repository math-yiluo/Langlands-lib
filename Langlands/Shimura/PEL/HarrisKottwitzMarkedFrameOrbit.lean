import Langlands.Shimura.PEL.HarrisKottwitzFrameOrbit
import Langlands.Shimura.PEL.HarrisKottwitzIntegralFrameRealization

/-! # Orbit comparison for two marked fixed points -/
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
set_option maxHeartbeats 4500000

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
  {U : TameLevel D p} (RU : IntegralRepresentation Dat P hAway compatibility U)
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
variable {D v RU g RW}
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
local notation "J" => frobeniusRegularEllipticClasses T
local notation "r" => fun i : J => tripleRepresentative D C T i.val
open IsLocalRing
local notation "e₀" => FiniteField.frobeniusExponent (ResidueField (CMIntegralTraitRing v.1))
local notation "V₀" => VirtualDatum C P v (e₀ * m)

set_option synthInstance.maxHeartbeats 300000

open VirtualDatum HarrisKottwitzPrimeLocalTuple.IntegralRepresentation
local notation "Fp" => T.extension.field.Carrier
local notation "W" => WittVector p κ
local notation "QW" => FractionRing W

variable (i : J)
local notation "V" => fixedPointVirtualDatum (RU := RU) (RW := RW) hU hm
local notation "Y₁" => fixedPointIsogenyClass (RU := RU) (RW := RW) hU c hdiv q₀ hq cq wq f hs hf T hm hv Kp he i
local notation "fr" => TripleConjugators U (g₀).unop⁻¹ T ((r) i)
local notation "pt" => Over.mk (traitAwayPoint v).hom
local notation "Af" => PrimeToFiniteAdeles p
local notation "tup" z:max => IntegralRepresentation.traitVirtualTuple v RW RU a₀ b₀ m hU (z).val.val
variable {μaway : Measure ((σ).PrimeToPoints p)}
  {μp : letI := T.extension.localData.topology
    Measure T.ExtensionPoints}
  (I : ∀ i : J, RegularTripleOrbitalData T ((r) i) μaway μp)

namespace MarkedFrame
variable {hU c hdiv q₀ hq cq wq f hs hf T hm hv Kp he i}
variable {Z₀ : V₀} {Δ : VirtualDieudonne p κ}
    {away : AwayComparison hAway compatibility Z₀ ((r) i).away}
    {crystal : CrystalComparison T.extension Z₀ Δ ((r) i).delta}
    {x y : fr} {z z' : (Y₁) Z₀}
local notation "Mark" => MarkedFrame (RU := RU) (RW := RW) hU c hdiv q₀ hq cq wq f hs hf T hm hv Kp he i Z₀ Δ away crystal
local notation "act" => Langlands.AbelianScheme.Tate.rationalHomMap pt (fun m => m.Coprime p)

/-- The tame level carried to the common rational object by the marking. -/
def transportedLevel (e : Mark x z) :=
  TameOrbit.postcomp (act e.iso.hom) ((tup z).representative.level.orbit (traitAwayPoint v))

/-- Test a period vector on the pullback of the integral crystal of the point. -/
def integralLocus (e : Mark x z) (u : Fp ⊗[ℚ] A) : Prop :=
  letI := Δ.charP
  letI := Δ.perfect
  ∀ w : (Δ.realization.obj ((V z.val.val).abelian.pDivisibleGroup p)).X,
    crystal.η u (Δ.pull p κ Z₀.abelian (V z.val.val).abelian e.iso.inv (1 ⊗ₜ[W] w)) ∈
      (algebraMap W QW).range

/-- On marked points the orbit comparison uses the same rational element at
both places. The inverse on the tame side comes from the inverse in the frame. -/
theorem orbitOf_eq_iff (e : Mark x z) (e' : Mark y z') :
    letI := T.extension.localData.topology
    letI := T.extension.localData.valuativeRel
    letI := T.extension.localData.localField
    (I i).orbitOf U g₀ x = (I i).orbitOf U g₀ y ↔
    ∃ h : (I i).diagonal,
      TameOrbit.postcomp (fun t => away.η (away.η.symm t * (h.val.1⁻¹).val.1.val))
        e.transportedLevel = e'.transportedLevel ∧
      ∀ u : Fp ⊗[ℚ] A, e.integralLocus (u * h.val.2.val.1.val) ↔ e'.integralLocus u := by
  let := T.extension.localData.topology
  let := T.extension.localData.valuativeRel
  let := T.extension.localData.localField
  refine ((I i).orbitOf_eq_iff_coordinates T U g₀ Kp he away.η away.η.injective
    (markingShift c T hv Z₀ Δ crystal) x y).trans (exists_congr fun h => and_congr ?_ ?_)
  · unfold transportedLevel awayTranslate
    rw [e.level, e'.level, TameOrbit.postcomp_mk, mul_inv_rev]
    simp only [Function.comp_def, LinearEquiv.symm_apply_apply, mul_assoc]
    rfl
  · exact forall_congr' fun u => iff_congr (e.lattice _).symm (e'.lattice u).symm

end MarkedFrame
end Langlands.Shimura.PEL.KottwitzPointCount
