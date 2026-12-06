import Langlands.Algebra.ExtendScalarsTensor
import Langlands.Shimura.PEL.HarrisTaylorCMScaledArtinComparison

/-! # Torsion limits and scalar extension on the scaled Harris CM tower -/

noncomputable section

universe wS wT wR

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open scoped TensorProduct

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true

namespace Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel

open NumberField _root_.Algebra Langlands.AbelianScheme HarrisPolarizedWeilLevel
open Langlands.AlgebraicGeometry.Picard Langlands.Scheme.Modules Langlands.AlgebraicGeometry
open Langlands.Shimura.Coefficients Langlands.Cohomology Langlands.Geometry
open Langlands.Global AdelicFunctoriality
open ArtinComparison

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
  (preservation : pullbackTensorComparisonIsIsoStatement.{0})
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
  (q : CMRepresentabilityStatement D C preservation composition unitCoherence
    associativity comparison symmetry stability square universality dualityNaturality
    polarizationStability compatibility h htor)
  (φ : AlgebraicClosure F →+* ℂ)
  [Module.Finite ℚ A]
  {K : Type} [Field K] [NumberField K]
  {W : Type} [AddCommGroup W] [Module K W] [Module.Finite K W]
  (p : Global.FinitePlace ℚ)
  (ρ : (D.rationalInvolution.baseChange K).AlgebraicRepresentation W)

set_option hygiene false in
local notation "R" => HarrisCoefficientIntegers K p
set_option hygiene false in
local notation "Galois" => Field.absoluteGaloisGroup F

set_option hygiene false in
local notation "geometricOver" => cmGeometricOverTower D C preservation composition
  unitCoherence associativity comparison symmetry stability square universality
  dualityNaturality polarizationStability compatibility h htor q

set_option hygiene false in
local notation "geometricSchemes" => cmGeometricSchemeTower D C preservation composition
  unitCoherence associativity comparison symmetry stability square universality
  dualityNaturality polarizationStability compatibility h htor q

set_option hygiene false in
local notation "complexOver" => cmHarrisComplexOverTower D C preservation composition
  unitCoherence associativity comparison symmetry stability square universality
  dualityNaturality polarizationStability compatibility h htor q φ

variable (existence : RelativeDualSchemeExistenceStatement.{0})
  (geometry : RelativeDualSchemeGeometryStatement.{0})
  (hRigid : ∀ U : SmallCMLevel D, CMGeometricCoarseRigidity D C preservation composition
    unitCoherence associativity comparison symmetry stability square universality
    compatibility h htor U.obj)
  (hunit : ∀ U : SmallCMLevel D, UnitIsIso ((complexOver).obj U) R)
  (hacyclic : ∀ U : SmallCMLevel D, HasAcyclicInverseImage ((complexOver).obj U) R)
  [∀ U : SmallCMLevel D, HasDerivedCategory.{wS}
    (EtaleDerivedSections.ModuleSheaf ((geometricSchemes).obj U) R)]
  [∀ U : SmallCMLevel D, HasDerivedCategory.{wT}
    (EtaleDerivedSections.ModuleSheaf ((complexOver).obj U).left R)]
  [HasDerivedCategory.{wR} (ModuleCat.{0} R)]

set_option hygiene false in
local notation "scaledTorsion" => cmHarrisScaledGaloisCohomologyAction D C
  preservation composition unitCoherence associativity comparison symmetry stability square
  universality dualityNaturality polarizationStability compatibility h htor q p ρ existence
  geometry hRigid

set_option hygiene false in
local notation "scaledAdic" => cmHarrisScaledAdicCohomology D C preservation composition
  unitCoherence associativity comparison symmetry stability square universality
  dualityNaturality polarizationStability compatibility h htor q p ρ existence geometry hRigid

set_option hygiene false in
local notation "topologicalTorsion" => cmHarrisScaledTopologicalTorsionCohomology D C preservation
  composition unitCoherence associativity comparison symmetry stability square universality
  dualityNaturality polarizationStability compatibility h htor q φ p ρ existence geometry hRigid
  hunit hacyclic

set_option hygiene false in
local notation "forgetGalois" => Action.forget (ModuleCat.{0} R) Galois

/-- Inverse limits of ordinary torsion cohomology on the complex point spaces
as a functor of the scaled level. -/
def cmHarrisScaledTopologicalAdicCohomology (i : ℕ) :
    (CMScaledLevel D ρ p)ᵒᵖ ⥤ ModuleCat.{0} R :=
  Functor.curry.obj (topologicalTorsion i) ⋙ lim

set_option hygiene false in
local notation "topologicalAdic" => cmHarrisScaledTopologicalAdicCohomology D C preservation
  composition unitCoherence associativity comparison symmetry stability square universality
  dualityNaturality polarizationStability compatibility h htor q φ p ρ existence geometry hRigid
  hunit hacyclic

/-- Taking the stage limits of the canonical comparison preserves its
naturality in the scaled level. -/
def cmHarrisScaledTopologicalAdicCohomologyIso (i : ℕ) :
    scaledAdic i ⋙ forgetGalois ≅ topologicalAdic i := by
  let F' := Functor.curry.obj (scaledTorsion i)
  let A' := Action (ModuleCat.{0} R) Galois
  let limA : (ℕᵒᵖ ⥤ A') ⥤ A' := lim
  let limM : (ℕᵒᵖ ⥤ ModuleCat.{0} R) ⥤ ModuleCat.{0} R := lim
  let P' := (Functor.whiskeringRight ℕᵒᵖ A' (ModuleCat.{0} R)).obj (forgetGalois)
  let e := cmHarrisScaledTopologicalTorsionCohomologyIso.{wS, wT, wR} D C preservation
    composition unitCoherence associativity comparison symmetry stability square universality
    dualityNaturality polarizationStability compatibility h htor q φ p ρ existence geometry hRigid
    hunit hacyclic i
  exact Functor.associator F' limA (forgetGalois) ≪≫
    Functor.isoWhiskerLeft F' (preservesLimitNatIso (forgetGalois)) ≪≫
    (Functor.associator F' P' limM).symm ≪≫
    Functor.isoWhiskerRight (Functor.curry.mapIso e) limM

section ScalarExtension

open Langlands.Shimura.LatticeGaloisRepresentation

variable {k O M : Type} [Field k] [CommRing O] [Field M] [Algebra O M]

private def forgetBaseChangeActionIso :
    Action.forget (ModuleCat.{0} O) (Field.absoluteGaloisGroup k) ⋙
        ModuleCat.extendScalars (algebraMap O M) ≅
      baseChangeActionFunctor (K := k) (O := O) (L := M) ⋙
        Action.forget (ModuleCat.{0} M) (Field.absoluteGaloisGroup k) :=
  NatIso.ofComponents (fun V =>
    Langlands.Scheme.Modules.extendScalarsAlgebraIso (CommRingCat.of O) (CommRingCat.of M) V.V)
    (by
      intro V W f
      let T := (ModuleCat.restrictScalars (algebraMap O M)).obj (ModuleCat.of M M)
      let eV := Langlands.Scheme.Modules.extendScalarsAlgebraIso
        (CommRingCat.of O) (CommRingCat.of M) V.V
      let eW := Langlands.Scheme.Modules.extendScalarsAlgebraIso
        (CommRingCat.of O) (CommRingCat.of M) W.V
      let f₁ := ((ModuleCat.extendScalars (algebraMap O M)).map f.hom ≫ eW.hom).hom
      let f₂ := (eV.hom ≫ ((baseChangeActionFunctor (L := M)).map f).hom).hom
      apply ModuleCat.hom_ext
      change f₁ = f₂
      apply LinearMap.ext
      intro x
      change (T ⊗[O] V.V) at x
      refine TensorProduct.inductionOn (motive := fun y : T ⊗[O] V.V => f₁ y = f₂ y) x ?_ ?_
      · intro s v
        rfl
      · intro x y hx hy
        simp only [map_add, hx, hy])

end ScalarExtension

variable (l : FinitePlacesAbove K p)

set_option hygiene false in
local notation "Kλ" => FiniteCompletion K l.1
set_option hygiene false in
local notation "extendλ" => ModuleCat.extendScalars (harrisCoefficientComponentMap K p l)

/-- Extension of the topological torsion limit to the coefficient completion. -/
def cmHarrisScaledTopologicalLambdaCohomology (i : ℕ) :
    (CMScaledLevel D ρ p)ᵒᵖ ⥤ ModuleCat.{0} Kλ :=
  topologicalAdic i ⋙ extendλ

set_option maxHeartbeats 1500000 in
/-- The scaled λ-adic cohomology after forgetting Galois agrees naturally
with extension of scalars of the inverse limit of ordinary torsion cohomology. -/
def cmHarrisScaledTopologicalLambdaCohomologyIso (i : ℕ) :
    cmHarrisScaledLambdaCohomology D C preservation composition unitCoherence
      associativity comparison symmetry stability square universality
      dualityNaturality polarizationStability compatibility h htor q p ρ existence geometry
      hRigid l i ⋙ Action.forget (ModuleCat.{0} Kλ) Galois ≅
      cmHarrisScaledTopologicalLambdaCohomology D C preservation composition unitCoherence
        associativity comparison symmetry stability square universality dualityNaturality
        polarizationStability compatibility h htor q φ p ρ existence geometry hRigid hunit hacyclic
        l i := by
  letI : Algebra R Kλ := harrisCoefficientComponentAlgebra K p l
  let B := LatticeGaloisRepresentation.baseChangeActionFunctor (K := F) (O := R) (L := Kλ)
  let Q := Action.forget (ModuleCat.{0} Kλ) Galois
  let e := cmHarrisScaledTopologicalAdicCohomologyIso.{wS, wT, wR} D C preservation
    composition unitCoherence associativity comparison symmetry stability square universality
    dualityNaturality polarizationStability compatibility h htor q φ p ρ existence geometry hRigid
    hunit hacyclic i
  exact Functor.associator (scaledAdic i) B Q ≪≫
    Functor.isoWhiskerLeft (scaledAdic i) (forgetBaseChangeActionIso (k := F) (O := R) (M := Kλ)).symm ≪≫
    (Functor.associator (scaledAdic i) (forgetGalois) (extendλ)).symm ≪≫
    Functor.isoWhiskerRight e (extendλ)

end Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel
