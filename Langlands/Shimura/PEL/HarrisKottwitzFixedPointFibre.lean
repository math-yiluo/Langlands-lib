import Langlands.Shimura.PEL.HarrisKottwitzFixedPointIndex

/-! # Counting geometric fixed points by regular triple class -/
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

private theorem finsum_by_class {X I : Type*} [Finite X] (π : X → I) (w : I → ℂ) :
    let term := fun i => (Nat.card {x // π x = i} : ℂ) * w i
    (Function.support term).Finite ∧ (∑ᶠ x, w (π x)) = ∑ᶠ i, term i := by
  classical
  let := Fintype.ofFinite X
  intro term
  let B := Finset.univ.image π
  have hs : Function.support term ⊆ (B : Set I) := by
    intro i hi
    by_contra h
    have : IsEmpty {x // π x = i} := ⟨fun x => h (Finset.mem_image.mpr
      ⟨x.val, Finset.mem_univ _, x.property⟩)⟩
    exact hi (by simp [term])
  refine ⟨B.finite_toSet.subset hs, ?_⟩
  rw [finsum_eq_sum_of_fintype, finsum_eq_sum_of_support_subset _ hs]
  calc
    _ = ∑ i ∈ B, ∑ x ∈ Finset.univ with π x = i, w i :=
      (Finset.sum_fiberwise_of_maps_to' (fun x _ =>
        Finset.mem_image_of_mem π (Finset.mem_univ x)) w).symm
    _ = _ := by
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [term, Finset.sum_const, nsmul_eq_mul, Nat.card_eq_fintype_card,
        Fintype.card_subtype]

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
variable (M : PointCountHeckeCoefficients D v ρ ℓ lam RU L (MulOpposite.op g⁻¹) RW)
  (ι : FiniteCompletion Kcoeff lam.1 →+* ℂ)
local notation "Kλ" => FiniteCompletion Kcoeff lam.1

/-- Geometric fixed points whose assigned regular class is `i`. -/
abbrev fixedPointRegularFibre (i : frobeniusRegularEllipticClasses T) :=
  {y : traitCorrespondenceFixedPoints v a b m //
    fixedPointRegularIndex hU y c hdiv q₀ hq cq wq f hs hf T hm hv Kp he = i}

/-- The geometric condition defining the fibre in terms of the CM triple. -/
def fixedPointRegularFibreEquiv (i : frobeniusRegularEllipticClasses T) :
    fixedPointRegularFibre (RU := RU) (RW := RW) hU c hdiv q₀ hq cq wq f hs hf T hm hv Kp he i ≃
    {y : traitCorrespondenceFixedPoints v a b m //
      KottwitzTriple.Equivalent (T.extension.frobenius.restrictScalars ℚ)
        (tripleRepresentative D C T i.val)
        (fixedPointCMData hU y c hdiv q₀ hq cq wq f hs hf T hm hv Kp he).val} :=
  Equiv.subtypeEquivRight fun y => eq_comm.trans
    (fixedPointRegularIndex_eq_iff hU y c hdiv q₀ hq cq wq f hs hf T hm hv Kp he i)

/-- For a finite fixed locus the contribution of each regular class is
its number of geometric fixed points times its rational character. -/
theorem fixedPointSum_eq_fibreCard [Finite (traitCorrespondenceFixedPoints v a b m)] :
    letI : Algebra Kcoeff ℂ := (ι.comp (algebraMap Kcoeff Kλ)).toAlgebra
    let term := fun i : frobeniusRegularEllipticClasses T =>
      (Nat.card (fixedPointRegularFibre (RU := RU) (RW := RW) hU c hdiv q₀ hq cq wq f hs hf T hm hv Kp he i) : ℂ) *
        LinearMap.trace ℂ (ℂ ⊗[Kcoeff] Vcoeff) ((D.coefficientRepresentation ρ)
          ((σ).diagonalPoints ℝ (tripleRepresentative D C T i.val).rational))
    (Function.support term).Finite ∧
      ι (traitFixedPointSum v a b (𝒪 := lam.1.adicCompletionIntegers Kcoeff)
        Kλ M.coefficientMap m / M.transportScalar) = ∑ᶠ i, term i := by
  let : Algebra Kcoeff ℂ := (ι.comp (algebraMap Kcoeff Kλ)).toAlgebra
  intro term
  rw [fixedPointSum_eq_regularIndex hU c hdiv q₀ hq cq wq f hs hf T hm hv Kp he M ι]
  exact finsum_by_class (fun y : traitCorrespondenceFixedPoints v a b m =>
    fixedPointRegularIndex hU y c hdiv q₀ hq cq wq f hs hf T hm hv Kp he)
    (fun i => LinearMap.trace ℂ (ℂ ⊗[Kcoeff] Vcoeff) ((D.coefficientRepresentation ρ)
      ((σ).diagonalPoints ℝ (tripleRepresentative D C T i.val).rational)))

end Langlands.Shimura.PEL.KottwitzPointCount
