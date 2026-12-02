import Langlands.Shimura.PEL.HarrisClozelSimilitudeTransferStatement
import Langlands.Shimura.Unitary.SimilitudeCohomologicalForms

/-! # The Matsushima occurrence on the Harris CM tower

The passage from automorphic forms to the cohomology of the Harris CM tower in the middle
degree: if `π_f` is an admissible representation of the finite adelic points of the
similitude group over a number field `K` with an embedding `j : K → ℂ`, with a nonzero vector
fixed by the level of a small level `U`, and `π_f` satisfies the embedding and cohomology
condition `IsCohomologicalAutomorphicFinitePart` in degree `r = n − 1` with coefficients `ρ`
(an irreducible `(𝔤, K_∞)`-module with nonzero cohomology, tensored with `π_f`, embeds into the
automorphic forms), then `π_f` occurs in degree `r` of the `λ`-adic cohomology of the tower
with coefficients `ρ` at level `U` (`CMHarrisMiddleDegreeOccurs`). Neither `π_f` nor `ρ` is
assumed irreducible, unlike in Kottwitz's form of Matsushima's formula (1992, printed p. 655),
which assumes both irreducible over `K̄`. The route is the algebraic decomposition of the
automorphic forms of the anisotropic group (Borel–Jacquet 4.3, 4.6), the Hecke-equivariant
decomposition of the cohomology of each of the `#ker¹(ℚ, GG)` copies of the compact Shimura
varieties (Borel–Wallach VII.5.2; Harris–Taylor III.1–2), the comparison of `λ`-adic and complex
cohomology and the fixed-vector comparison. The
statement is not proved here. See `HarrisCMMatsushimaOccurrenceStatement.md`.
-/

noncomputable section

universe wS wR

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open scoped TensorProduct

set_option autoImplicit false
set_option quotPrecheck false

namespace Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel

open NumberField _root_.Algebra Langlands.AbelianScheme HarrisPolarizedWeilLevel
open Langlands.AlgebraicGeometry.Picard Langlands.Scheme.Modules
open Langlands.Shimura.Coefficients Langlands.Geometry
open Langlands.Global AdelicFunctoriality
open Langlands.Shimura.CompactOpenLevel Langlands.Shimura.RestrictedLevelColimit
open Langlands.Shimura.SmallLevelGaloisTower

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

/-- **The Matsushima occurrence on the Harris CM tower** (Matsushima's formula: Borel–Wallach
VII.5.2; Kottwitz 1992, printed p. 655), for the tower parameters `preservation … hRigid`. If `D` is a
division algebra and `3 ≤ r + 1` or there is a real place other than `C.distinguished`, then
for every number field `K` with `j : K → ℂ`, every representation `π_f` of the finite adelic
points of the similitude group on a `K`-vector space `V`, every algebraic representation `ρ`
of the similitude group over `K` on a finite-dimensional space `W` and every small level `U`:
if `π_f` is admissible, has a nonzero vector fixed by the level
`(inverseOpposite U.obj).subgroup` of `U`, and satisfies the embedding and cohomology condition
`IsCohomologicalAutomorphicFinitePart D C j π_f ρ r`, then
`CMHarrisMiddleDegreeOccurs … ρ π_f U`: under the fixed-vector comparison in degree `r`, the
Hecke multiplicity space of `π_f ⊗_K K_λ` in degree `r` at `U` is nonzero at every place
`λ` of `K` above every prime `ℓ`. No irreducibility of `π_f` or `ρ` is assumed. The
statement is not proved here. -/
def CMHarrisMatsushimaOccurrenceStatement : Prop :=
  D.IsDivision →
  (3 ≤ r + 1 ∨ ∃ τ, τ ≠ C.distinguished) →
  ∀ (K : Type) [Field K] [NumberField K] (j : K →+* ℂ)
    (V : Type) [AddCommGroup V] [Module K V]
    (πf : Representation K D.rationalInvolution.FiniteAdelicPoints V)
    (W : Type) [AddCommGroup W] [Module K W] [Module.Finite K W]
    (ρ : (D.rationalInvolution.baseChange K).AlgebraicRepresentation W)
    (U : SmallCMLevel D),
    Langlands.IsAdmissible πf →
    (∃ v : V, v ≠ 0 ∧ ∀ g ∈ (inverseOpposite U.obj).subgroup, πf g v = v) →
    D.IsCohomologicalAutomorphicFinitePart C j πf ρ r →
    CMHarrisMiddleDegreeOccurs.{wS, wR} D C preservation composition unitCoherence
      associativity comparison symmetry stability square universality dualityNaturality
      polarizationStability compatibility h htor q existence geometry hRigid ρ πf U

end Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel
