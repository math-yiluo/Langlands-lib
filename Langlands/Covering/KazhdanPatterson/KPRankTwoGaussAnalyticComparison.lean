import Langlands.Covering.KazhdanPatterson.KPRankTwoGaussDiagonalComparison
import Langlands.Covering.KazhdanPatterson.KPEisensteinContinuationKFiniteStatement
import Langlands.Covering.KazhdanPatterson.KPExceptionalResidueKFiniteStatement
import Langlands.Covering.KazhdanPatterson.KPEisensteinSeriesBasicProperties
import Langlands.Covering.KazhdanPatterson.KPEisensteinFlatCenterCharacter
import Langlands.Global.Factors.HeckeCompletedLFunctionTwist

noncomputable section

set_option autoImplicit false

namespace Langlands.KazhdanPatterson.KPRankTwoAdelicCoverData

open NumberField (IsTotallyComplex InfinitePlace)
open KTheory Filter _root_.MeasureTheory
open Langlands.Global (Adeles HeckeCharacter FinitePlace AdeleQuotient RationalGL)
open Langlands.Covering.GenuineAutomorphic
open NormalizedTwoCocycle.Extension (projection)
open KPRankTwoGaussExpansion
open scoped Classical

attribute [local instance] trivialCoefficientAction

universe u

variable {K : Type u} [Field K] [NumberField K] [IsTotallyComplex K]
  {n : ℕ} [NeZero n] {hζ : (primitiveRoots n K).Nonempty} (C : KPRankTwoAdelicCoverData hζ)
  {S : Finset (FinitePlace K)}

local notation "D" => C.datum
local notation "V" => KTheory.NumberFieldPlace K
local notation "P" => Fin 2 → ℂ
local notation "Pr" => kpNumberFieldAdelicProjection D
open Langlands.Global.HeckeEulerProduct (inverseEulerProduct)
open scoped NumberField

local notation "R[" K ", " S "]" => Set.integer (R := 𝓞 K) (S : Set (FinitePlace K)) K

variable [CompactSpace (AdeleQuotient K)] {ψ : AddChar (Adeles K) Circle}
  {ε : rootsOfUnity n K →* ℂˣ} {σ : ℝ}

open Langlands.Global (diagonal)
open Langlands.Automorphic

/-- The compact-finite continuation, residue and Whittaker properties, together
with the product formula for the same cover and coefficient character. -/
def GaussAnalyticInputs (ε : rootsOfUnity n K →* ℂˣ) : Prop :=
  letI := C.localTopology
  letI := C.localTopologicalGroup
  (∃ μ, KPEisensteinContinuationKFiniteProperties D 0 C.isOpen_liftedLevel
    C.isLocalHomeomorph_projection coefficient_pow C.rationalLift C.projection_rationalLift ε μ) ∧
  KPExceptionalResidueKFiniteProperties D 0 C.isOpen_liftedLevel
    C.isLocalHomeomorph_projection coefficient_pow C.rationalLift C.projection_rationalLift ε ∧
  KPEisensteinWhittakerContinuationKFiniteProperties D 0 C.isOpen_liftedLevel
    C.isLocalHomeomorph_projection coefficient_pow C.rationalLift C.projection_rationalLift ε ∧
  KPRankTwoEisensteinWhittakerProductAt D C.gaussFlatRationalLift ε

/-- The character for the Whittaker coefficient at the identity. -/
def gaussScaledCharacter (ψ : AddChar (Adeles K) Circle) (x : Kˣ) : AddChar (Adeles K) Circle :=
  ψ.compAddMonoidHom (AddMonoidHom.mulLeft (diagonal K x))

omit [IsTotallyComplex K] [CompactSpace (AdeleQuotient K)] in
theorem gaussScaledCharacter_properties (hψ : IsKPRankTwoGaussAdditiveCharacter ψ S) (x : Kˣ) :
    Continuous (gaussScaledCharacter ψ x) ∧
    (∀ a : K, gaussScaledCharacter ψ x (diagonal K a) = 1) ∧
    ∃ z, gaussScaledCharacter ψ x z ≠ 1 := by
  refine ⟨hψ.1.comp (continuous_const.mul continuous_id), fun a => ?_, ?_⟩
  · change ψ (diagonal K x * diagonal K a) = 1
    rw [← map_mul]
    exact hψ.2.1 _
  · obtain ⟨z, hz⟩ := hψ.2.2.1
    refine ⟨diagonal K (x⁻¹ : Kˣ) * z, ?_⟩
    change ψ (diagonal K x * (diagonal K (x⁻¹ : Kˣ) * z)) ≠ 1
    rwa [← mul_assoc, ← map_mul, Units.mul_inv, map_one, one_mul]

/-- The rank-two change of character for rationally invariant functions on the cover. -/
def GaussWhittakerScaling (ψ : AddChar (Adeles K) Circle) (x : Kˣ) : Prop :=
  letI := C.localTopology
  letI := (D).adelicTopology
  ∀ g : (D).cocycle.Extension → ℂ, (∀ γ z, g (C.rationalLift γ * z) = g z) →
    borelWhittakerCoefficient C.gaussUnipotentFamily (gaussScaledCharacter ψ x) g 1 =
      borelWhittakerCoefficient C.gaussUnipotentFamily ψ g
        (C.rationalLift (GroupScheme.GeneralLinear.diagonalMatrixUnits K ![x, 1]))

set_option maxHeartbeats 2600000 in
/-- The diagonal comparison provides the local meromorphic comparison via the
compact-finite Eisenstein and Whittaker properties and rational scaling. -/
theorem hasLocalComparison_of_gaussAnalyticInputs [IsPrincipalIdealRing R[K, S]]
    (ha : C.GaussAnalyticInputs ε)
    {X : R[K, S]} {φ : KPGaussSeriesCharacter K S n}
    (χ : {χ : HeckeCharacter K // φ.IsHeckeExtension χ}) (hφ : φ.HasAbsoluteExponent σ)
    (I : KPRankTwoGaussWhittakerInduction C S ψ (X : K) ε (fun v => localUpper D (Sum.inl v))
      (fun v => C.gaussWeylLift (Sum.inl v)) χ.val σ)
    {x : Kˣ} (hx : (X : K) = (x : K)) (B : C.GaussContinuedFamilies I.omega ψ x)
    (hψ : IsKPRankTwoGaussAdditiveCharacter ψ S) (T : KPGaussRepresentativeFamily ψ S n X)
    (hscale : C.GaussWhittakerScaling ψ x) :
    HasKPRankTwoGaussLocalComparison (kpGaussDirichletSeriesNormTwist hζ ε⁻¹ ψ X φ T χ) σ
      (kpGaussRootCharacter n χ.val = HeckeCharacter.normPower K 1) := by
  let _ := C.localTopology
  let _ := C.localTopologicalGroup
  let _ := (D).adelicTopology
  obtain ⟨⟨μ, Eis, Mw, U, hE⟩, hres, hW, hprod⟩ := ha
  have hω := I.isWhittakerCharacter.2.1
  obtain ⟨hdom, hmero, _⟩ := hE I.omega _ hω I.exponent
  obtain ⟨Λ, hΛ⟩ := (kpGaussRootCharacter n χ.val).exists_isCompletedLFunction
  obtain ⟨f, hf, H, M, hH, hM, hM₀, hcompare⟩ :=
    C.exists_gaussDiagonalWhittaker_comparison hprod χ hφ I hx B hψ T hΛ
  obtain ⟨hc, hrat, hne⟩ := gaussScaledCharacter_properties hψ x
  refine hasKPRankTwoGaussLocalComparison_of_completedWhittakerKFinite
    (Eis := Eis I.omega) (U := U I.omega) hW χ.property hφ hω I.exponent I.rootCharacter hΛ
    (fun ν hν f hf F hF => (hdom ν hν f hf F hF).1) (fun f hf g => (hmero f hf g).1)
    hc hrat hne hf ?_ hH hM hM₀ ?_
  · intro hex
    refine (hres I.omega _ hω I.exponent hex (fun _ _ => kpGaussRootCharacter n χ.val) ?_
      (fun _ _ => Λ) (fun _ _ _ => hΛ) (Eis I.omega) (U I.omega)
      (fun ν hν f hf F hF => (hdom ν hν f hf F hF).1) (fun f hf g => (hmero f hf g).1)).1
    intro i j hij
    obtain ⟨rfl, rfl⟩ : i = 0 ∧ j = 1 := by omega
    exact I.rootCharacter
  · intro ν hν hd
    have hmem := flatBorelFamily_mem_kpEisensteinSections D 0 C.isOpen_liftedLevel
      C.isLocalHomeomorph_projection coefficient_pow C.rationalLift C.projection_rationalLift hf.1 ν
    have hinv := kpEisensteinSeries_isRationalInvariant D C.rationalLift 0 C.isOpen_liftedLevel
      C.isLocalHomeomorph_projection coefficient_pow C.projection_rationalLift hmem
    have heq : kpRankTwoWhittakerAtOne C.isOpen_liftedLevel C.isLocalHomeomorph_projection
        coefficient_pow C.rationalLift C.projection_rationalLift (gaussScaledCharacter ψ x)
        (Eis I.omega ν f) = C.gaussDiagonalWhittaker ψ x f ν := by
      rw [(hdom ν hd f hf _ (isFlatBorelFamily_flatBorelFamily Pr f)).1]
      exact hscale _ hinv
    simp only [kpRankTwoCompletedWhittaker, heq]
    exact hcompare ν hν.2.2 hd

end Langlands.KazhdanPatterson.KPRankTwoAdelicCoverData
