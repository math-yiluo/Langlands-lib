import Langlands.Shimura.PEL.HarrisKottwitzFibreMeasure
import Langlands.Shimura.PEL.HarrisKottwitzTripleConjugators
import Langlands.Shimura.PEL.HarrisKottwitzVirtualIsogeny

/-! # Polarized isogeny classes within a regular fibre -/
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

open IsLocalRing
local notation "e₀" => FiniteField.frobeniusExponent (ResidueField (CMIntegralTraitRing v.1))
local notation "V₀" => VirtualDatum C P v (e₀ * m)

/-- The polarized object associated to a geometric fixed point, retaining
its original arithmetic period and forgetting the level. -/
def fixedPointVirtualDatum (z : X) : V₀ :=
  virtualDatumOfFixedTuple (IntegralRepresentation.traitVirtualTuple v RW RU a₀ b₀ m hU z) hm

variable (i : J)
local notation "B₀" => H × (R) i
local notation "F₀'" => TripleConjugators U g T ((r) i)
local notation "π₀" => (I i).orbitOf U g₀
local notation "V" => fixedPointVirtualDatum (RU := RU) (RW := RW) hU hm
local notation "Y₀" => (Y) i
local notation "P₀" => regularFibreParameters (g := g) (U := U) c T I i

/-- If either local test has no supporting conjugators, neither side
of the regular fibre classification has elements. -/
theorem regularFibreEquiv_of_no_conjugators (h₀ : ¬ Nonempty F₀') : Nonempty (Y₀ ≃ P₀) := by
  have hY : IsEmpty Y₀ := ⟨fun z => h₀
    (fixedPoint_tripleConjugators hU z.val c hdiv q₀ hq cq wq f hs hf T hm hv Kp he i z.property)⟩
  have hP : IsEmpty P₀ := by
    refine ⟨fun x => h₀ ?_⟩
    obtain ⟨y, _⟩ := (I i).surjective_orbitOf U g₀ x.2.2
    exact ⟨by simpa using y⟩
  exact ⟨Equiv.equivOfIsEmpty _ _⟩

/-- The isogeny class of a virtual object within the given geometric fibre. -/
abbrev fixedPointIsogenyClass (Z₀ : V₀) := {z : Y₀ // (V z.val).Isogenous Z₀}

local notation "Y₁" => fixedPointIsogenyClass (RU := RU) (RW := RW) hU c hdiv q₀ hq cq wq f hs hf T hm hv Kp he i

/-- Project to orbits after realizing the pairs of frames in one isogeny class. -/
theorem isogenyClassEquiv_of_frames (Z₀ : V₀)
    (realize : TripleConjugators U (g₀).unop⁻¹ T ((r) i) → (Y₁) Z₀)
    (onto : Function.Surjective realize)
    (identifies : ∀ x y, realize x = realize y ↔ π₀ x = π₀ y) :
    Nonempty ((Y₁) Z₀ ≃ (O) i) := by
  choose lift hlift using onto
  refine ⟨Equiv.ofBijective (fun z => π₀ (lift z)) ⟨?_, ?_⟩⟩
  · intro z z' hzz
    exact (hlift z).symm.trans (((identifies _ _).mpr hzz).trans (hlift z'))
  · intro o
    obtain ⟨x, rfl⟩ := (I i).surjective_orbitOf U g₀ o
    exact ⟨realize x, (identifies _ _).mp (hlift _)⟩

/-- The two Hasse factors may index any complete, pairwise non-isogenous
family of virtual objects giving the stated orbit sets. -/
theorem regularFibreEquiv_of_isogenyClasses {B : Type*} (e : B ≃ B₀) (Z₀ : B → V₀)
    (cover : ∀ z : Y₀, ∃ j, (V z.val).Isogenous (Z₀ j))
    (separate : ∀ j k, (Z₀ j).Isogenous (Z₀ k) → j = k)
    (orbits : ∀ j, Nonempty ((Y₁) (Z₀ j) ≃ (O) i)) :
    Nonempty (Y₀ ≃ P₀) := by
  let E₀ := fun j => (orbits j).some
  let project : B × (O) i → Y₀ := fun x => ((E₀ x.1).symm x.2).val
  have hb : Function.Bijective project := by
    constructor
    · rintro ⟨j, u⟩ ⟨k, w⟩ hw
      change ((E₀ j).symm u).val = ((E₀ k).symm w).val at hw
      have hu := ((E₀ j).symm u).property
      rw [hw] at hu
      have hjk := separate j k (hu.symm.trans ((E₀ k).symm w).property)
      subst k
      exact Prod.ext rfl ((E₀ j).symm.injective (Subtype.ext hw))
    · intro z
      obtain ⟨j, hj⟩ := cover z
      refine ⟨(j, E₀ j ⟨z, hj⟩), ?_⟩
      exact congrArg Subtype.val ((E₀ j).symm_apply_apply ⟨z, hj⟩)
  exact ⟨(Equiv.ofBijective project hb).symm.trans
    ((Equiv.prodCongr e (Equiv.refl _)).trans (Equiv.prodAssoc _ _ _))⟩

end Langlands.Shimura.PEL.KottwitzPointCount
