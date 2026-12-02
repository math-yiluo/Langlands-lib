import Langlands.Shimura.PEL.HarrisCMMatsushimaOccurrenceStatement
import Langlands.Shimura.PEL.RightFrame.HarrisClozelAutomorphicTransferStatement

/-! # Stable descent with the middle-degree occurrence from the automorphic transfer

`clozelStableDescentOccurrence_of_automorphicTransfer_of_matsushima` proves
`ClozelStableDescentOccurrenceStatement` from Clozel's automorphic similitude transfer
(`ClozelAutomorphicSimilitudeTransferStatement`) and the Matsushima occurrence on the Harris
CM tower (`CMHarrisMatsushimaOccurrenceStatement`): the transfer gives `π_f`, `ρ` and `U` with
`IsClozelSimilitudeTransfer`, a fixed vector at the level of `U` and the cohomological
automorphic condition in degree `r`, and the Matsushima occurrence turns the last two, with
the admissibility of `π_f` contained in `IsClozelSimilitudeTransfer`, into
`CMHarrisMiddleDegreeOccurs`. See `HarrisClozelStableDescentReduction.md`.
-/

noncomputable section

universe wS wR

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite

set_option autoImplicit false
set_option quotPrecheck false

namespace Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel.RightFrame

open NumberField _root_.Algebra Langlands.AbelianScheme HarrisPolarizedWeilLevel
open Langlands.AlgebraicGeometry.Picard Langlands.Scheme.Modules
open Langlands.Shimura.Coefficients Langlands.Geometry
open Langlands.Global

variable {E F A : Type}
  [Field E] [NumberField E] [IsTotallyReal E]
  [Field F] [NumberField F] [IsTotallyComplex F] [IsCMField F]
  [Algebra E F] [IsQuadraticExtension E F]
  [Ring A] [Algebra E A] [Algebra F A] [IsScalarTower E F A]
  [Algebra ℚ A] [IsScalarTower ℚ E A] [IsScalarTower ℚ F A]
  {r : ℕ} (D : CentralSimpleUnitaryData E F A (r + 1))
  {L : Type} [Field L] [NumberField L] [IsCMField L]
  [IsQuadraticExtension ℚ L] [Algebra L F]
  {τ₀ : L →+* ℂ}
  (C : HarrisSignatureCharts D.toSecondKindInvolution (r + 1)
    (harrisCMSection E (algebraMap L F) τ₀))
  [Module.Finite ℚ A]

variable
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
  (existence : RelativeDualSchemeExistenceStatement.{0})
  (geometry : RelativeDualSchemeGeometryStatement.{0})
  (hRigid : ∀ U : SmallCMLevel D, CMGeometricCoarseRigidity D C preservation composition
    unitCoherence associativity comparison symmetry stability square universality
    compatibility h htor U.obj)

/-- **Stable descent with the middle-degree occurrence, from the automorphic transfer and the
Matsushima occurrence.** `ClozelAutomorphicSimilitudeTransferStatement D C` and
`CMHarrisMatsushimaOccurrenceStatement … hRigid` imply
`ClozelStableDescentOccurrenceStatement … hRigid`. The transfer statement and the target
state the same hypotheses on `T`, but their elaborated forms differ in auxiliary proofs of
instance arguments, so the transfer is applied to `T` and its hypotheses under
`with_unfolding_none`, which matches these terms up to proof irrelevance without unfolding
definitions. -/
theorem clozelStableDescentOccurrence_of_automorphicTransfer_of_matsushima
    (hC : ClozelAutomorphicSimilitudeTransferStatement D C)
    (hM : CMHarrisMatsushimaOccurrenceStatement.{wS, wR} D C preservation composition
      unitCoherence associativity comparison symmetry stability square universality
      dualityNaturality polarizationStability compatibility h htor q existence geometry
      hRigid) :
    ClozelStableDescentOccurrenceStatement.{wS, wR} D C preservation composition unitCoherence
      associativity comparison symmetry stability square universality dualityNaturality
      polarizationStability compatibility h htor q existence geometry hRigid := by
  intro i₁ i₂ i₃ hD hn v₀ hsplit hdiv hqs S P w hw hreg hcsd hloc χ hχ hSχ b hb
  dsimp only
  intro hCST hG T hT hlocal hinf hstab
  have key := @hC i₁ i₂ i₃ hD hn v₀ hsplit hdiv hqs S P w hw hreg hcsd hloc χ hχ hSχ b hb hCST hG
  with_unfolding_none have k := key T hT hlocal hinf hstab
  obtain ⟨K, _, _, j, V, _, _, πf, W, _, _, _, ρ, U, ht, hfix, hcoh⟩ := k
  exact ⟨K, _, _, j, V, _, _, πf, W, _, _, _, ρ, U, ht,
    hM hD hn K j V πf W ρ U ht.1 hfix hcoh⟩

end Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel.RightFrame
