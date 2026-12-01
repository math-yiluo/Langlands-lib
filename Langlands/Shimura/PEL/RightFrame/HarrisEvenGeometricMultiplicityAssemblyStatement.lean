import Langlands.Shimura.PEL.RightFrame.HarrisMiddleDegreeGaloisStatement
import Langlands.Shimura.PEL.HarrisTaylorCMDivisionRepresentabilityStatement
import Langlands.Shimura.Unitary.HarrisEvenOnePlaceDatumStatement

/-! # Assembly of the geometric endpoint of Harris's Theorem 1.2 with multiplicity

The geometric endpoint `HarrisEvenGeometricMultiplicityStatement`, for a CM field in
universe `0` (`HarrisEvenGeometricMultiplicityUniverseZeroStatement`), follows from four
statements: the one-place division datum of Harris's construction
(`HarrisEvenOnePlaceDatumStatement`), the representability of the CM moduli problem of a
division datum (`DivisionCMRepresentabilityStatement`), Clozel's transfer with the
occurrence in the middle degree (`ClozelMiddleDegreeOccurrenceStatement`) and the
middle-degree Galois representation of that transfer
(`HarrisMiddleDegreeGaloisStatement`), the last three on every datum. This module states
the last three on every datum, the endpoint in universe `0` and the implication. None of
them is proved here. See `HarrisEvenGeometricMultiplicityAssemblyStatement.md`.
-/

noncomputable section

universe wS wR uV uW

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite

set_option autoImplicit false

namespace Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel.RightFrame

open NumberField _root_.Algebra Langlands.AbelianScheme HarrisPolarizedWeilLevel
open Langlands.AlgebraicGeometry.Picard Langlands.Scheme.Modules
open Langlands.Shimura.Coefficients Langlands.Geometry
open Langlands.Global AdelicFunctoriality
open Langlands.AlgebraicGeometry

/-- **Representability on every division datum.** For every Kottwitz datum in universe
`0` (a totally real field `E`, a CM field `F` quadratic over it, an algebra `A` with an
involution of the second kind `D` of rank `n`, an imaginary quadratic field `L` with an
embedding `τ₀` and Harris's charts `C`) and all the geometric prerequisites,
`DivisionCMRepresentabilityStatement` holds: if `D` is a division algebra, the CM moduli
problem is representable at every sufficiently small level. The statement is not proved
here. -/
def DivisionCMRepresentabilityEveryDatumStatement : Prop :=
  ∀ {E F A : Type}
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
    (htor : TorsionFiniteEtaleStatement.{0}),
    DivisionCMRepresentabilityStatement D C preservation composition unitCoherence
      associativity comparison symmetry stability square universality dualityNaturality
      polarizationStability compatibility h htor

/-- **Clozel's transfer with the middle-degree occurrence on every datum.** For every
Kottwitz datum in universe `0` of rank `n = r + 1` with `A` finite over `ℚ`, all the
geometric prerequisites, every representability witness `q`, the relative dual
statements and every family `hRigid` of coarse-rigidity witnesses at the small levels,
`ClozelMiddleDegreeOccurrenceStatement` holds, with the derived-category instances in
universes `wS` and `wR`. The statement is not proved here. -/
def ClozelMiddleDegreeOccurrenceEveryDatumStatement : Prop :=
  ∀ {E F A : Type}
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
    (existence : RelativeDualSchemeExistenceStatement.{0})
    (geometry : RelativeDualSchemeGeometryStatement.{0})
    (hRigid : ∀ U : SmallCMLevel D, CMGeometricCoarseRigidity D C preservation composition
      unitCoherence associativity comparison symmetry stability square universality
      compatibility h htor U.obj),
    ClozelMiddleDegreeOccurrenceStatement.{wS, wR} D C preservation composition
      unitCoherence associativity comparison symmetry stability square universality
      dualityNaturality polarizationStability compatibility h htor q existence geometry
      hRigid

/-- **The middle-degree Galois representation on every datum.** For every Kottwitz datum
in universe `0` of rank `n = r + 1` with `A` finite over `ℚ`, all the geometric
prerequisites, every representability witness `q`, the relative dual statements and
every family `hRigid` of coarse-rigidity witnesses at the small levels,
`HarrisMiddleDegreeGaloisStatement` holds, with the derived-category instances in
universes `wS` and `wR` and the Galois representations in universe `uV`. The statement is
not proved here. -/
def HarrisMiddleDegreeGaloisEveryDatumStatement : Prop :=
  ∀ {E F A : Type}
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
    (existence : RelativeDualSchemeExistenceStatement.{0})
    (geometry : RelativeDualSchemeGeometryStatement.{0})
    (hRigid : ∀ U : SmallCMLevel D, CMGeometricCoarseRigidity D C preservation composition
      unitCoherence associativity comparison symmetry stability square universality
      compatibility h htor U.obj),
    HarrisMiddleDegreeGaloisStatement.{wS, wR, uV} D C preservation composition
      unitCoherence associativity comparison symmetry stability square universality
      dualityNaturality polarizationStability compatibility h htor q existence geometry
      hRigid

/-- **The geometric endpoint for CM fields in universe `0`**:
`HarrisEvenGeometricMultiplicityStatement` with the CM field in `Type`, the Galois
representations in universe `uV` and the local factors of the presentations attaching
the spectra in universe `uW`. With `harris1998Multiplicity_of_evenGeometric` it gives
`Harris1998Theorem12CuspidalMultiplicityStatement.{0, uV, uW}`. The statement is not
proved here. -/
def HarrisEvenGeometricMultiplicityUniverseZeroStatement : Prop :=
  Langlands.GaloisRepresentation.HarrisEvenGeometricMultiplicityStatement.{0, uV, uW}

/-- **Assembly of the geometric endpoint** (Clozel 1991, Théorèmes 5.3 and 5.7 and §5.3,
printed pp. 141–144, with Harris 1997, §§1–2, for the datum of the CM composite): the
one-place division datum (`HarrisEvenOnePlaceDatumStatement`), representability on every
division datum, Clozel's transfer with the middle-degree occurrence on every datum and
the middle-degree Galois representation on every datum, the last two with the
derived-category instances in universe `1`, imply the geometric endpoint
`HarrisEvenGeometricMultiplicityStatement` for CM fields in universe `0`, with the Galois
representations in universe `uV` and the local factors of the presentations in universe
`uW`. The statement is not proved here. -/
def HarrisEvenGeometricMultiplicityAssemblyStatement : Prop :=
  Langlands.Shimura.FiniteUnitary.HarrisEvenOnePlaceDatumStatement →
  DivisionCMRepresentabilityEveryDatumStatement →
  ClozelMiddleDegreeOccurrenceEveryDatumStatement.{1, 1} →
  HarrisMiddleDegreeGaloisEveryDatumStatement.{1, 1, uV} →
  HarrisEvenGeometricMultiplicityUniverseZeroStatement.{uV, uW}

end Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel.RightFrame
