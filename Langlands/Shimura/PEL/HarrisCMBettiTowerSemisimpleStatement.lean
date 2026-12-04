import Langlands.Shimura.PEL.HarrisCMMatsushimaBettiReduction
import Mathlib.RepresentationTheory.Semisimple

/-! # Semisimplicity of the complexified Betti tower of the Harris CM Shimura varieties -/

noncomputable section

open CategoryTheory AlgebraicGeometry Opposite

set_option autoImplicit false

namespace Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel

open NumberField _root_.Algebra Langlands.AbelianScheme HarrisPolarizedWeilLevel
open Langlands.AlgebraicGeometry.Picard Langlands.Scheme.Modules Langlands.AlgebraicGeometry
open Langlands.Shimura.Coefficients Langlands.Geometry Langlands.Global AdelicFunctoriality
open Langlands.Shimura.CompactOpenLevel Langlands.Shimura.RestrictedLevelColimit
open Langlands.Shimura.SmallLevelGaloisTower

variable {E F A : Type}
  [Field E] [NumberField E] [IsTotallyReal E]
  [Field F] [NumberField F] [IsTotallyComplex F]
  [Algebra E F] [IsQuadraticExtension E F]
  [Ring A] [Algebra E A] [Algebra F A]
  [Algebra ℚ A] [IsScalarTower ℚ E A]
  {r : ℕ} (D : CentralSimpleUnitaryData E F A (r + 1))
  {L : Type} [Field L] [NumberField L] [IsCMField L]
  [IsQuadraticExtension ℚ L] [Algebra L F]
  {τ₀ : L →+* ℂ}
  (C : HarrisSignatureCharts D.toSecondKindInvolution (r + 1)
    (harrisCMSection E (algebraMap L F) τ₀))
  [Module.Finite ℚ A]
  {K : Type} [Field K] [NumberField K]
  {W : Type} [AddCommGroup W] [Module K W]
  (ρ : (D.rationalInvolution.baseChange K).AlgebraicRepresentation W)

/-- **Semisimplicity of the complexified Betti tower** (Harris–Taylor 2001, §III.2, printed
p. 103; Borel–Wallach, Theorem VII.5.2): if every nonzero element of `A` is a unit, then for
every embedding `K → ℂ`, every finite type `I` and every degree `i`, the smooth representation
of the finite-adelic points `G(A_f)` of the unitary similitude group on the Betti tower
`colim_U ℂ ⊗_K (I → H^i(Sh_U(ℂ), W))` is semisimple, for every algebraic representation of
that group over `K` on a finite-dimensional `K`-vector space `W`. -/
def CMHarrisComplexBettiTowerSemisimpleStatement
    [IsCMField F] [IsScalarTower E F A] [IsScalarTower ℚ F A] [Module.Finite K W] : Prop :=
  (∀ a : A, a ≠ 0 → IsUnit a) → ∀ [Algebra K ℂ] (I : Type) [Finite I] (i : ℕ),
    Representation.IsSemisimpleRepresentation
      (towerAction (cmHarrisComplexBettiLevelCohomology D C ρ I i)
        (isLevelTrivial_cmHarrisComplexBettiLevelCohomology D C ρ I i)).V.representation

end Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel
