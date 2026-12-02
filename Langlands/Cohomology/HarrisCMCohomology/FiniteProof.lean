import Langlands.Cohomology.HarrisCMCohomology.FinitenessReduction
import Langlands.Cohomology.EtaleFiniteness.ProperReduction
import Langlands.Cohomology.EtaleFiniteness.ModuleAbelianProof
import Langlands.Cohomology.EtaleFiniteness.ConstantPrimeProof
import Langlands.Cohomology.EtaleFiniteness.ConstantCharProof

/-!
# Finiteness of geometric CM torsion cohomology: proof

This module proves `HarrisCMCohomologyFiniteStatement`: every étale cohomology module of every
stage of the original geometric CM torsion coefficient system on `X̄_U` is finite.

The reduction `harrisCMCohomologyFinite_of_properEtaleFiniteness` derives it from
`ProperEtaleFinitenessStatement` (SGA 4 XIV, Corollaire 1.2, for finite locally constant
sheaves of modules) for the proper structure morphism `X̄_U ⟶ Spec F̄`. That statement is
`properEtaleFiniteness_of_statements` applied to the comparison of module and abelian étale
cohomology (`etaleModuleAbelianCohomology`, Stacks Tag 03FD) and to finiteness for the constant
sheaves `ℤ/ℓ` (`properConstantPrimeEtaleFiniteness` for `ℓ` invertible in the base field,
`properConstantCharEtaleFiniteness` for `ℓ` the characteristic).

## Main statement

- `Langlands.Cohomology.HarrisCMCohomology.harrisCMCohomologyFinite`
-/

noncomputable section

open CategoryTheory AlgebraicGeometry

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true

namespace Langlands.Cohomology.HarrisCMCohomology

open NumberField _root_.Algebra Langlands.AbelianScheme Langlands.Shimura Langlands.Shimura.PEL
open Langlands.AlgebraicGeometry.Picard Langlands.Scheme.Modules
open Langlands.Shimura.Coefficients Langlands.Geometry
open Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel
open Langlands.Shimura.PEL.HarrisPolarizedWeilLevel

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

open Langlands.AlgebraicGeometry

variable (q : CMRepresentabilityStatement D C preservation composition unitCoherence
  associativity comparison symmetry stability square universality dualityNaturality
  polarizationStability compatibility h htor)
  (U : SmallCMLevel D)
  [Module.Finite ℚ A]
  {K : Type} [Field K] [NumberField K]
  {W : Type} [AddCommGroup W] [Module K W] [Module.Finite K W]
  (ρ : (D.rationalInvolution.baseChange K).AlgebraicRepresentation W)
  (p : Global.FinitePlace ℚ) (m : ℕ) (hm : m ≠ 0)
  (existence : RelativeDualSchemeExistenceStatement.{0})
  (geometry : RelativeDualSchemeGeometryStatement.{0})
  (hRigid : CMGeometricCoarseRigidity D C preservation composition
    unitCoherence associativity comparison symmetry stability square universality
    compatibility h htor U.obj)

/-- **Finiteness of geometric CM torsion cohomology.** Every étale cohomology module
`H^degree(X̄_U, B_r)` of every stage `B_r` of the original geometric CM torsion coefficient
system on `X̄_U = X_U ×_{Spec F} Spec F̄` is finite. -/
theorem harrisCMCohomologyFinite :
    HarrisCMCohomologyFiniteStatement D C preservation composition unitCoherence
      associativity comparison symmetry stability square universality dualityNaturality
      polarizationStability compatibility h htor q U ρ p m hm existence geometry hRigid :=
  harrisCMCohomologyFinite_of_properEtaleFiniteness D C preservation composition
    unitCoherence associativity comparison symmetry stability square universality
    dualityNaturality polarizationStability compatibility h htor q U ρ p m hm existence
    geometry hRigid
    (properEtaleFiniteness_of_statements etaleModuleAbelianCohomology
      (fun _ _ _ _ g _ ℓ _ => properConstantPrimeEtaleFiniteness g ℓ)
      (fun _ _ _ _ g _ p _ _ => properConstantCharEtaleFiniteness g p) _ _)

end Langlands.Cohomology.HarrisCMCohomology
