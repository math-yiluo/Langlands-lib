import Langlands.Shimura.PEL.HarrisCMBettiLevelMatsushimaStatement
import Langlands.Shimura.Unitary.SimilitudeRationalSmoothFunctions

/-! # The de Rham comparison at each small level of the Harris CM Shimura varieties

`cmHarrisSmoothLevelCohomology D C ρ i` is the presheaf on compact open levels
`K ↦ H^i(𝔤_ℂ, K∞; C^∞(GG(ℚ)\GG(𝔸))^K ⊗ W_ℂ)`, where `C^∞(GG(ℚ)\GG(𝔸))` is the space of smooth
`GG(ℚ)`-invariant functions (`CentralSimpleUnitaryData.rationalSmoothFunctions`) and an arrow
with element `g` acts by right translation by `g`. `CMHarrisBettiSmoothLevelStatement` asserts
that for a division algebra its restriction to the small CM levels is isomorphic, as a presheaf,
to the complexified Betti cohomology `U ↦ ℂ ⊗_K H^i(Sh_U(ℂ), W)`.
See `HarrisCMBettiSmoothLevelStatement.md`.
-/

noncomputable section

open CategoryTheory AlgebraicGeometry Opposite

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel

open NumberField _root_.Algebra Langlands.AbelianScheme HarrisPolarizedWeilLevel
open Langlands.AlgebraicGeometry.Picard Langlands.Scheme.Modules Langlands.AlgebraicGeometry
open Langlands.Shimura.Coefficients Langlands.Geometry Langlands.Global AdelicFunctoriality
open Langlands.Shimura.CompactOpenLevel Langlands.Shimura.RestrictedLevelColimit
open Langlands.Shimura.SmallLevelGaloisTower Langlands.Shimura.LevelHecke KottwitzReal

attribute [local instance 100] LieRing.ofAssociativeRing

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

/-- The relative Lie algebra cohomology `H^i(𝔤_ℂ, K∞; C^∞(GG(ℚ)\GG(𝔸))^K ⊗ W_ℂ)` of the smooth
`GG(ℚ)`-invariant functions fixed by a compact open level `K` of `GG(𝔸_f)`, with coefficients
in `W_ℂ = ℂ ⊗_K W`, as a presheaf on compact open levels: an arrow with element `g` acts by
right translation by `g` on functions. -/
abbrev cmHarrisSmoothLevelCohomology [IsScalarTower E F A] [Algebra K ℂ] (i : ℕ) :
    (CompactOpenLevel D.rationalInvolution.FiniteAdelicPoints)ᵒᵖ ⥤ ModuleCat.{0} ℂ :=
  levelTensorCohomologyPresheaf (W := D.rationalSmoothFunctions) (E := TensorProduct K ℂ W)
    (L := D.complexLieAlgebra) (σG := D.rationalFiniteAction)
    (D.rationalKAction C) (D.rationalLie C)
    (D.rationalFiniteAction_rationalKAction C) (D.rationalFiniteAction_rationalLie C)
    (D.archimedeanPair C) (D.coefficientKRepresentation C ρ) (D.coefficientLie ρ) i

/-- **The de Rham comparison at each small level** (derived from de Rham's theorem with local
coefficients and Borel–Wallach, Proposition VII.2.5 and Corollary VII.2.7): if `A` is a
division algebra, then for every embedding `K → ℂ` and every degree `i`, the complexified
Betti cohomology `U ↦ ℂ ⊗_K H^i(Sh_U(ℂ), W)` is isomorphic, as a presheaf on the small CM
levels, to `U ↦ H^i(𝔤_ℂ, K∞; C^∞(GG(ℚ)\GG(𝔸))^{K_U} ⊗ W_ℂ)`, where `K_U` is the
ordinary level of `U`, with Betti pullbacks corresponding to right translation of functions by
the ordinary element of a transporter. -/
def CMHarrisBettiSmoothLevelStatement
    [IsCMField F] [IsScalarTower E F A] [IsScalarTower ℚ F A] [Module.Finite K W] : Prop :=
  D.IsDivision → ∀ [Algebra K ℂ] (i : ℕ),
    Nonempty (cmHarrisBettiLevelCohomology D C ρ i ⋙
        extensionUsingAlgebra (inferInstance : Algebra K ℂ) ≅
      (cmHarrisInverseOppositeLevel D).op ⋙ cmHarrisSmoothLevelCohomology D C ρ i)

end Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel
