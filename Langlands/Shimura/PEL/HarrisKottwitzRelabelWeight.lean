import Langlands.Shimura.PEL.HarrisKottwitzHeckeRelabel
import Langlands.Shimura.PEL.HarrisKottwitzTraitLocalWeight
import Langlands.Shimura.PEL.HarrisAwayFrameIntegralOrbit

/-! # Invariance of normalized fixed-point traces under Hecke relabeling -/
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
set_option maxHeartbeats 2000000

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
variable {D v ρ ℓ lam RU L g RW} {m : ℕ}

local notation "Kλ" => FiniteCompletion Kcoeff lam.1
private local instance : IsAlgClosed κ := by
  let := placeClosedResidueAlgebra v.1
  let := placeClosedResidue_isAlgClosure v.1
  exact IsAlgClosure.isAlgClosed (IsLocalRing.ResidueField (CMIntegralTraitRing v.1))
local notation "σ" => D.rationalInvolution
local notation "φ" => (FiniteExtension.completionMap ℓ.1 lam.1).toRatAlgHom
local notation "c" => IntegralRepresentation.traitAwayPoint v

omit [IsCMField K] [Module.Finite Kcoeff Vcoeff] in
private theorem weight_of_hom {z : traitCorrespondenceFixedPoints v a b m}
    {y : traitGeometricBase v ⟶ RW.scheme}
    (t : IntegralRepresentation.FixedTuple RW a₀ b₀ (traitGeometricFrobenius v m) y)
    (η : t.representative.tuple.AwayFrame hAway compatibility c)
    (hη : t.representative.level.orbit c = TameOrbit.mk _ (fun x => η.1 x))
    (hy : (traitFixedPointHomEquiv v (RW.levelMap a₀ RU) (RW.levelMap b₀ RU) m z).1 = y) :
    M.traitLocalWeight z = ρ.pointTrace ((σ).pointsMap φ
      (DefiniteForms.primeToLocalMap σ p ℓ (t.traitFramedFrobenius η hη))) := by
  subst y
  exact M.traitLocalWeight_eq t η hη

namespace HeckeRelabel
open CompactOpenLevel
variable {g' : (σ).PrimeToPoints p}
local notation "g₁" => MulOpposite.op g'⁻¹
local notation "a₁" => heckeLeft U U g₁
local notation "b₁" => heckeRight U U g₁
variable (RW' : IntegralRepresentation Dat P hAway compatibility (heckeLevel U U g₁))
  (M' : PointCountHeckeCoefficients D v ρ ℓ lam RU L g₁ RW')
  (e : heckeLevel U U g₀ ≅ heckeLevel U U g₁)
  (ha : (a₀).element⁻¹ * (e.hom ≫ a₁).element ∈ U.subgroup)
  (hb : (b₀).element⁻¹ * (e.hom ≫ b₁).element ∈ U.subgroup)
local notation "a'" => traitLevelMap v (RW'.levelMap a₁ RU)
local notation "b'" => traitLevelMap v (RW'.levelMap b₁ RU)
local notation "E₀" => traitFixedPointHomEquiv v (RW.levelMap a₀ RU) (RW.levelMap b₀ RU) m
local notation "E₁" => traitFixedPointHomEquiv v (RW'.levelMap a₁ RU) (RW'.levelMap b₁ RU) m

variable {RW'}
  {y : traitGeometricBase v ⟶ RW.scheme}
  (t : IntegralRepresentation.FixedTuple RW a₀ b₀ (traitGeometricFrobenius v m) y)
  (η : t.representative.tuple.AwayFrame hAway compatibility c)
  (hη : t.representative.level.orbit c = TameOrbit.mk _ (fun x => η.1 x))
local notation "t'" => tuple RW' e ha hb t
local notation "η'" => AwayFrame.precomp η e.hom.element

omit [IsCMField K] in
include hη in
private theorem translated_frame :
    (t').representative.level.orbit c = TameOrbit.mk _ (fun x => (η').1 x) := by
  change TameOrbit.translate e.hom (t.representative.level.orbit c) = _
  rw [hη, TameOrbit.translate_mk]
  rfl

local notation "hη'" => translated_frame (RW' := RW') e ha hb t η hη
local notation "δ" => t.traitFramedFrobenius η hη
local notation "δ'" => (t').traitFramedFrobenius η' hη'

omit [IsCMField K] in
private theorem translated_conj : IsConj δ δ' := by
  let u := e.hom.element.unop
  refine isConj_iff.mpr ⟨u, ?_⟩
  suffices hh : u * δ = δ' * u by rw [hh, mul_inv_cancel_right]
  apply MulOpposite.op_injective
  apply pointValue_injective (D := D) (p := p)
  change (u.val.1 : B) * ((δ).val.1 : B) = ((δ').val.1 : B) * (u.val.1 : B)
  apply η.1.injective
  have ht := (t').traitFramedFrobenius_apply η' hη' 1
  simp only [AwayFrame.precomp_apply, one_mul] at ht
  exact (t.traitFramedFrobenius_apply η hη (u.val.1 : B)).symm.trans ht

include ha hb in
omit [IsCMField K] [Module.Finite Kcoeff Vcoeff] in
private theorem weight_eq (z : traitCorrespondenceFixedPoints v a b m)
    (z' : traitCorrespondenceFixedPoints v a' b' m)
    (hy : ((E₁) z').1 = ((E₀) z).1 ≫ RW.levelMap e.hom RW')
    (hU : TameLevelSufficientlySmall D p U) : M.traitLocalWeight z = M'.traitLocalWeight z' := by
  let t₀ := IntegralRepresentation.traitVirtualTuple v RW RU a₀ b₀ m hU z
  obtain ⟨η₀, h₀⟩ := t₀.representative.level.represented c
  have hf := translated_frame (RW' := RW') e ha hb t₀ η₀ h₀
  rw [weight_of_hom M t₀ η₀ h₀ rfl,
    weight_of_hom M' (tuple RW' e ha hb t₀) (AwayFrame.precomp η₀ e.hom.element) hf hy]
  exact ρ.pointTrace_conj (((σ).pointsMap φ).map_isConj
    ((DefiniteForms.primeToLocalMap σ p ℓ).map_isConj
      (translated_conj (RW' := RW') e ha hb t₀ η₀ h₀)))

/-- The bijection on geometric fixed points induced by the source isomorphism. -/
def fixedPointEquiv : traitCorrespondenceFixedPoints v a b m ≃
    traitCorrespondenceFixedPoints v a' b' m :=
  (E₀).trans ((homEquiv RU RW RW' e ha hb (traitGeometricFrobenius v m)).trans (E₁).symm)

variable (m) (ι : FiniteCompletion Kcoeff lam.1 →+* ℂ)
local notation "tr" l₁:max l₂:max N:max => ι (traitFixedPointSum v l₁ l₂
  (𝒪 := lam.1.adicCompletionIntegers Kcoeff) Kλ (N).coefficientMap m / (N).transportScalar)

include ha hb in
omit [IsCMField K] [Module.Finite Kcoeff Vcoeff] in
private theorem sum_eq (hU : TameLevelSufficientlySmall D p U) :
    tr a b M = tr a' b' M' := by
  rw [M.traitFixedPointSum_eq_localWeight ι, M'.traitFixedPointSum_eq_localWeight ι]
  let H := homEquiv RU RW RW' e ha hb (traitGeometricFrobenius v m)
  let E := fixedPointEquiv (v := v) (m := m) (RU := RU) (RW := RW) (RW' := RW') e ha hb
  rw [← finsum_comp_equiv E]
  refine finsum_congr (fun z => congrArg ι (weight_eq M M' e ha hb z (E z) ?_ hU))
  exact congrArg Subtype.val ((E₁).apply_symm_apply (H ((E₀) z)))

omit [IsCMField K] [Module.Finite Kcoeff Vcoeff] in
/-- Normalized trait traces are constant on each away double coset, including
cosets on which the combined Hecke test function vanishes. -/
theorem trace_eq_of_mem (hU : TameLevelSufficientlySmall D p U)
    (hg : g' ∈ DoubleCoset.doubleCoset g (inverseOpposite U).subgroup
      (inverseOpposite U).subgroup) : tr a b M = tr a' b' M' := by
  obtain ⟨k, hk, l, hl, rfl⟩ := DoubleCoset.mem_doubleCoset.mp hg
  let x := (MulOpposite.op k⁻¹)⁻¹
  have hx : x ∈ U.subgroup := U.subgroup.inv_mem ((mem_inverseOpposite U k).mp hk)
  have hy : (g₀)⁻¹ * x * MulOpposite.op (k * g * l)⁻¹ ∈ U.subgroup := by
    rw [show (g₀)⁻¹ * x * MulOpposite.op (k * g * l)⁻¹ = MulOpposite.op l⁻¹ by
      simp only [x, mul_inv_rev, MulOpposite.op_mul]; group]
    exact (mem_inverseOpposite U l).mp hl
  refine sum_eq (m := m) M M' (heckeRelabelIso hx hy) ?_ ?_ ι hU
  · change (1 : TameGroup D p)⁻¹ * (x * 1) ∈ U.subgroup
    simpa using hx
  · change (g₀)⁻¹ * (x * MulOpposite.op (k * g * l)⁻¹) ∈ U.subgroup
    rwa [← mul_assoc]

end HeckeRelabel
end Langlands.Shimura.PEL.KottwitzPointCount
