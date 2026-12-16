import Langlands.Shimura.PEL.HarrisKottwitzMarkedFrameIntegral
import Langlands.Shimura.PEL.HarrisKottwitzMarkedFrameChange
import Langlands.Shimura.PEL.HarrisKottwitzCrystalPolarizationLift
import Langlands.Shimura.PEL.HarrisKottwitzVirtualPeriodBasis

/-! # Prime-local lift of a comparison between equal frames -/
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
open private FixedTuple.traitGeometricResidueChar from
  Langlands.Shimura.PEL.HarrisKottwitzTraitVirtualGenuineFrobenius
private local instance : CharP κ p := FixedTuple.traitGeometricResidueChar (v := v)
private local instance : IsAlgClosed κ := by
  let := placeClosedResidueAlgebra v.1
  let := placeClosedResidue_isAlgClosure v.1
  exact IsAlgClosure.isAlgClosed (ResidueField (CMIntegralTraitRing v.1))
open private VirtualDatum.lift_of_pull_integral from
  Langlands.Shimura.PEL.HarrisKottwitzCrystalPolarizationLift
variable {d : VirtualDieudonne.FiniteSource p κ} {wd : d.D.CoherentDual}
local notation "Δ₀" => d.withDual wd
variable {Z₀ : V₀}
    {away : AwayComparison hAway compatibility Z₀ ((r) i).away}
    {crystal : CrystalComparison T.extension Z₀ Δ₀ ((r) i).delta}
    {x y : fr} {z z' : (Y₁) Z₀}
local notation "Mark" => MarkedFrame (RU := RU) (RW := RW) hU c hdiv q₀ hq cq wq f hs hf T hm hv Kp he i Z₀ Δ₀ away crystal
local notation "act" => Langlands.AbelianScheme.Tate.rationalHomMap pt (fun m => m.Coprime p)

set_option maxRecDepth 5000
open Langlands.PrimeLocalIntegers
local notation "X₁" => V z.val.val
local notation "X₂" => V z'.val.val

section
variable {X : V₀}
local notation "M" => (Δ₀).realization.obj (X.abelian.pDivisibleGroup p)
local notation "α" => (Δ₀).pull p κ Z₀.abelian X.abelian

omit [IsCMField K] [Module.Finite ℚ A] in
include hv in
/-- The integral locus detects integral vectors at a virtually isomorphic source. -/
theorem integral_of_tests (l : Rationalization.of X.abelian ≅ Rationalization.of Z₀.abelian)
    (hl : X.Intertwines Z₀ l.hom) (u : (M).RationalSpace)
    (hu : ∀ t : Fp ⊗[ℚ] A, (∀ w : (M).X,
      crystal.η t (α l.inv (1 ⊗ₜ[W] w)) ∈ (algebraMap W QW).range) →
      crystal.η t (α l.inv u) ∈ (algebraMap W QW).range) :
    ∃ w : (M).X, u = 1 ⊗ₜ[W] w := by
  classical
  obtain ⟨b₁, hb⟩ := X.toVirtualTwist.exists_periodBasis d (Module.finBasis _ _)
  refine crystal.integral_of_inverse_tests (B' := X.abelian) l X.dimension b₁ X.frobenius ?_
    (Intertwines.inv (f := l) hl).1 u hu
  intro j
  exact (congrArg (fun n : ℕ => (M).rationalFrobenius^[n] (b₁.baseChange QW j))
    (traitCMTriple_period (C := C) (m := m) c T hv)).trans (hb j)

end

/-- The comparison of two markings in the same pair of frames is prime-local. -/
theorem exists_homP (e : Mark x z) (e' : Mark x z') :
    ∃ l : HomP p (X₁).abelian (X₂).abelian,
      homPToHom0 p _ _ l = (e.iso.trans e'.iso.symm).hom := by
  let := T.extension.localData.topology
  let := T.extension.localData.valuativeRel
  let := T.extension.localData.localField
  refine VirtualDatum.lift_of_pull_integral (Δ₀) (e.iso.trans e'.iso.symm).hom ?_
  intro w
  refine integral_of_tests (crystal := crystal) (X := X₁) (hv := hv) e.iso e.intertwines _ ?_
  intro t ht
  have ht' : e'.integralLocus t := (e'.lattice t).2 ((e.lattice t).1 ht)
  have h : comp0 _ _ _ e.iso.inv (e.iso.trans e'.iso.symm).hom = e'.iso.inv := by
    change e.iso.inv ≫ (e.iso.trans e'.iso.symm).hom = _
    simp
  have hmap := congrArg ((Δ₀).pull p κ Z₀.abelian (X₂).abelian) h
  rw [VirtualDieudonne.pull_comp] at hmap
  have hw := DFunLike.congr_fun hmap (1 ⊗ₜ[W] w)
  rw [LinearMap.comp_apply] at hw
  rw [hw]
  exact ht' w

/-- The comparison has a prime-local inverse by symmetry of the two markings. -/
theorem exists_primeToPIso (e : Mark x z) (e' : Mark x z') :
    ∃ l : (CoefficientExtension.of (X₁).abelian : PrimeToPCategory p Z) ≅
      CoefficientExtension.of (X₂).abelian,
      homPToHom0 p _ _ l.hom = (e.iso.trans e'.iso.symm).hom := by
  obtain ⟨f₁, h₁⟩ := e.exists_homP e'
  obtain ⟨f₂, h₂⟩ := e'.exists_homP e
  refine ⟨⟨f₁, f₂, ?_, ?_⟩, h₁⟩
  · apply homPToHom0_injective_of_multiplicationIsogeny p (X₁).abelian (X₁).abelian
    change homPToHom0 p _ _ (compP p _ _ _ f₁ f₂) = homPToHom0 p _ _ (idP p _)
    rw [homPToHom0_compP, homPToHom0_idP, h₁, h₂]
    exact (e.iso.trans e'.iso.symm).hom_inv_id
  · apply homPToHom0_injective_of_multiplicationIsogeny p (X₂).abelian (X₂).abelian
    change homPToHom0 p _ _ (compP p _ _ _ f₂ f₁) = homPToHom0 p _ _ (idP p _)
    rw [homPToHom0_compP, homPToHom0_idP, h₁, h₂]
    exact (e.iso.trans e'.iso.symm).inv_hom_id

/-- Prime-local isomorphism of the underlying abelian varieties in equal frames. -/
def primeLocalIso (e : Mark x z) (e' : Mark x z') :
    (CoefficientExtension.of (X₁).abelian : PrimeToPCategory p Z) ≅
      CoefficientExtension.of (X₂).abelian :=
  (e.exists_primeToPIso e').choose

theorem primeLocalIso_hom (e : Mark x z) (e' : Mark x z') :
    homPToHom0 p _ _ (e.primeLocalIso e').hom = (e.iso.trans e'.iso.symm).hom :=
  (e.exists_primeToPIso e').choose_spec

end MarkedFrame
end Langlands.Shimura.PEL.KottwitzPointCount
