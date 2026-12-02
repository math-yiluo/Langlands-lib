import Langlands.Shimura.PEL.HarrisTaylorCMBettiLevelCohomology
import Langlands.Shimura.PEL.HarrisTaylorCMLambdaTower
import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings

/-! # Naturality of the λ-adic and Betti comparison on the Harris CM tower -/

noncomputable section

universe wS wR

open CategoryTheory AlgebraicGeometry Opposite
open scoped TensorProduct

set_option autoImplicit false
set_option quotPrecheck false

namespace Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel

open NumberField _root_.Algebra Langlands.AbelianScheme HarrisPolarizedWeilLevel
open Langlands.AlgebraicGeometry.Picard Langlands.Scheme.Modules Langlands.AlgebraicGeometry
open Langlands.Shimura.Coefficients Langlands.Geometry Langlands.Global AdelicFunctoriality

variable {E F A : Type}
  [Field E] [NumberField E] [IsTotallyReal E]
  [Field F] [NumberField F] [IsTotallyComplex F] [IsCMField F]
  [Algebra E F] [IsQuadraticExtension E F]
  [Ring A] [Algebra E A] [Algebra F A] [IsScalarTower E F A]
  [Algebra ℚ A] [IsScalarTower ℚ E A] [IsScalarTower ℚ F A]
  {n : ℕ} (D : CentralSimpleUnitaryData E F A n)
  {L : Type} [Field L] [NumberField L] [IsCMField L]
  [IsQuadraticExtension ℚ L] [Algebra L F]
  {τ₀ : L →+* ℂ}
  (C : HarrisSignatureCharts D.toSecondKindInvolution n
    (harrisCMSection E (algebraMap L F) τ₀))
  [Module.Finite ℚ A]
  {K : Type} [Field K] [NumberField K]
  {W : Type} [AddCommGroup W] [Module K W] [Module.Finite K W]
  (ρ : (D.rationalInvolution.baseChange K).AlgebraicRepresentation W)

/-- Betti cohomology on a product of the complex tower with a finite discrete index set.
The transporter acts on each component by the Betti pullback. -/
def cmHarrisBettiComponentLevelCohomology (I : Type) (i : ℕ) :
    (SmallCMLevel D)ᵒᵖ ⥤ ModuleCat.{0} K where
  obj U := ModuleCat.of K (I → cmHarrisBettiCohomology D C ρ U.unop i)
  map b := ModuleCat.ofHom <| LinearMap.pi fun j =>
    ((cmHarrisBettiLevelCohomology D C ρ i).map b).hom.comp (LinearMap.proj j)
  map_id U := by
    simp only [CategoryTheory.Functor.map_id, ModuleCat.hom_id]
    ext f j
    rfl
  map_comp a b := by
    simp only [Functor.map_comp, ModuleCat.hom_comp]
    ext f j
    rfl

variable (preservation : pullbackTensorComparisonIsIsoStatement.{0})
  (composition : PullbackTensorCompositionStatement.{0})
  (unitCoherence : PullbackTensorUnitCoherenceStatement.{0})
  (associativity : ExplicitPullbackTensorAssociativityStatement.{0})
  (comparison : TensorMonoidalLeftUnitorComparisonStatement.{0})
  (symmetry : PullbackTensorSymmetryStatement.{0})
  (stability : PicardZeroPullbackStatement.{0})
  (square : MumfordBundlePicardZeroStatement.{0})
  (universality : PicardZeroUniversalBaseChangeStatement.{0})
  (dualityNaturality : DualAbelianBaseChangeNaturalityStatement.{0})
  (polarizationStability : PolarizationBaseChangeStatement.{0})
  (compatibility : RelativeFiniteWeilTransitionStatement.{0})
  (h : Global.RationalProfiniteIntegerAdeleComparison)
  (htor : TorsionFiniteEtaleStatement.{0})

variable (q : CMRepresentabilityStatement D C preservation composition unitCoherence
  associativity comparison symmetry stability square universality dualityNaturality
  polarizationStability compatibility h htor)
  (existence : RelativeDualSchemeExistenceStatement.{0})
  (geometry : RelativeDualSchemeGeometryStatement.{0})
  (hRigid : ∀ U : SmallCMLevel D, CMGeometricCoarseRigidity D C preservation composition
    unitCoherence associativity comparison symmetry stability square universality
    compatibility h htor U.obj)

set_option hygiene false in
local notation "uniformization" => CMHarrisComplexUniformization D C preservation composition
  unitCoherence associativity comparison symmetry stability square universality dualityNaturality
  polarizationStability compatibility h htor q

set_option hygiene false in
local notation "derivedInstances(" ℓ ")" => ∀ U : SmallCMLevel D, HasDerivedCategory.{wS}
    (EtaleDerivedSections.ModuleSheaf ((cmGeometricSchemeTower D C preservation composition
      unitCoherence associativity comparison symmetry stability square universality
      dualityNaturality polarizationStability compatibility h htor q).obj U)
        (HarrisCoefficientIntegers K ℓ))

set_option hygiene false in
local notation "lambdaCohomology(" ℓ "," lam "," i ")" =>
  cmHarrisLambdaLevelCohomology.{wS, wR} D C preservation composition unitCoherence
    associativity comparison symmetry stability square universality dualityNaturality
    polarizationStability compatibility h htor q ℓ ρ existence geometry hRigid lam i

/-- The `λ`-adic comparison for a complex uniformization, as an isomorphism of presheaves
on all small-level transporters. The Betti side uses the product indexed by the
uniformization's copies of the quotient and the normalized `K`-linear pullbacks. -/
def CMHarrisLambdaBettiNaturalityStatement : Prop :=
  ∀ (u : uniformization) (_hdiv : ∀ a : A, a ≠ 0 → IsUnit a)
    (ℓ : Global.FinitePlace ℚ) [derivedInstances(ℓ)]
    [HasDerivedCategory.{wR} (ModuleCat.{0} (HarrisCoefficientIntegers K ℓ))]
    (lam : FinitePlacesAbove K ℓ) (i : ℕ),
    Nonempty
      (lambdaCohomology(ℓ, lam, i) ⋙
          Action.forget (ModuleCat.{0} (FiniteCompletion K lam.1)) (Field.absoluteGaloisGroup F) ≅
        cmHarrisBettiComponentLevelCohomology D C ρ u.index i ⋙
          ModuleCat.extendScalars (algebraMap K (FiniteCompletion K lam.1)))

theorem cmHarrisLambdaBettiComparison_of_naturality
    (hnat : CMHarrisLambdaBettiNaturalityStatement.{wS, wR} D C ρ preservation composition
      unitCoherence associativity comparison symmetry stability square universality dualityNaturality
      polarizationStability compatibility h htor q existence geometry hRigid)
    (U : SmallCMLevel D) :
    CMHarrisLambdaBettiComparisonStatement.{wS, wR} D C preservation composition unitCoherence
      associativity comparison symmetry stability square universality dualityNaturality
      polarizationStability compatibility h htor q ρ existence geometry hRigid U := by
  intro u hdiv ℓ _ _ lam i
  obtain ⟨e⟩ := hnat u hdiv ℓ lam i
  let M := FiniteCompletion K lam.1
  let H := ModuleCat.of K (u.index → cmHarrisBettiCohomology D C ρ U i)
  have hTensor : (ModuleCat.extendScalars (algebraMap K M)).obj H =
      ModuleCat.of M (M ⊗[K] H) := by
    change (letI : Algebra K M := (algebraMap K M).toAlgebra
      ModuleCat.of M (M ⊗[K] H)) = _
    rw [toAlgebra_algebraMap]
  exact ⟨(e.app (op U)).toLinearEquiv.trans ((eqToIso hTensor).toLinearEquiv)⟩

end Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel
