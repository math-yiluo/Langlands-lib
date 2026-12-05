import Langlands.Shimura.PEL.HarrisTaylorCMKottwitzIsolatingHeckeFunction

/-! # Kottwitz's Euler–Poincaré integrality on the Harris CM tower

Kottwitz (1992), Lemma 4.2 (printed p. 660), with Matsushima's formula and the integrality of
`a(π_f)` (printed p. 657), shows that the virtual dimension of the `π_f`-multiplicity space of
the cohomology of the canonical Shimura variety `S_K` is `N_∞ · a(π_f)`. The complex points of
the PEL moduli space of level `K` are `|ker¹(ℚ, G)|` copies of `S_K(ℂ)` (Kottwitz, J. Amer.
Math. Soc. 5 (1992), §8), so its virtual dimension is `|ker¹(ℚ, G)| · N_∞ · a(π_f)`, an integer
multiple of `N_∞` that does not depend on the coefficient place `λ`. This module states this
on the Harris CM tower at the level `U`, with the Hecke multiplicity spaces
`W^i(π_f)_λ = Hom_{H(K_U)}(π_f^{K_U} ⊗_K K_λ, N^i_λ)` and `N_∞ = n`:

* `CMHarrisKottwitzEulerCharacteristicStatement`.

The statement is an input of Kottwitz's spectral isolation (5.4),
`RightFrame.CMHarrisKottwitzSpectralIsolationStatement`. See
`HarrisTaylorCMKottwitzEulerCharacteristic.md`.
-/

noncomputable section

universe wS wR

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite Polynomial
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
open Langlands.Cohomology.Weights
open Langlands.AlgebraicGeometry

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

variable (q : CMRepresentabilityStatement D C preservation composition unitCoherence
  associativity comparison symmetry stability square universality dualityNaturality
  polarizationStability compatibility h htor)

variable [Module.Finite ℚ A]
  {K : Type} [Field K] [NumberField K]
  {W : Type} [AddCommGroup W] [Module K W] [Module.Finite K W]
  (ρ : (D.rationalInvolution.baseChange K).AlgebraicRepresentation W)
  (existence : RelativeDualSchemeExistenceStatement.{0})
  (geometry : RelativeDualSchemeGeometryStatement.{0})
  (hRigid : ∀ U : SmallCMLevel D, CMGeometricCoarseRigidity D C preservation composition
    unitCoherence associativity comparison symmetry stability square universality
    compatibility h htor U.obj)
  (U : SmallCMLevel D)

set_option hygiene false in
local notation "levelSheaf(" ℓ ", " U' ")" =>
  EtaleDerivedSections.ModuleSheaf ((cmGeometricSchemeTower D C preservation composition
    unitCoherence associativity comparison symmetry stability square universality
    dualityNaturality polarizationStability compatibility h htor q).obj U')
      (HarrisCoefficientIntegers K ℓ)

set_option hygiene false in
local notation "derivedInstances(" ℓ ")" =>
  ∀ U' : SmallCMLevel D, HasDerivedCategory.{wS} (levelSheaf(ℓ, U'))

set_option hygiene false in
/-- `π_f ⊗_K K_λ`. -/
local notation "τλ" =>
  (Module.End.baseChangeHom K (FiniteCompletion K lam.1) V).toMonoidHom.comp πf

set_option hygiene false in
/-- The Hecke multiplicity space
`W^i(π_f)_λ = Hom_{H(K_U)}((π_f ⊗_K K_λ)^{K_U}, (H^i(S, W)_λ ⊗_{K_λ} K_λ)^{K_U})`. -/
local notation "heckeMultiplicity(" i ")" => cmHarrisLambdaTowerHeckeMultiplicity D C preservation
  composition unitCoherence associativity comparison symmetry stability square universality
  dualityNaturality polarizationStability compatibility h htor q ℓ ρ existence geometry
  hRigid lam i (FiniteCompletion K lam.1) (τλ) U

set_option linter.unusedVariables false in
/-- **Kottwitz (1992), Lemma 4.2 with Matsushima's formula**: the Euler–Poincaré
characteristic of the `π_f`-multiplicity spaces is `n` times an integer independent of `λ`.
Assume that every nonzero element of `A` is a unit, that `3 ≤ n` or there is a real place other
than the distinguished one, that `ρ` is irreducible over `K̄`, and that `π_f` is an admissible
representation of `GG(A_f)` over `K`, irreducible over `K̄`, with a nonzero vector fixed by the
ordinary level `K_U` of `U`. Then there is an integer `a` such that for every coefficient place
`λ` (with both derived-category instance families)
`∑_{i ≤ 2(n - 1)} (-1)^i dim_{K_λ} W^i(π_f)_λ = n · a`,
where `W^i(π_f)_λ = Hom_{H(K_U)}((π_f ⊗_K K_λ)^{K_U}, N^i_λ)` is the Hecke multiplicity space
of `π_f` in the vectors `N^i_λ` of `H^i(S, W)_λ` fixed by `K_U`
(`cmHarrisLambdaTowerHeckeMultiplicity`).

Origin of the integer. Write `S_K` for the canonical Shimura variety of level `K = K_U` of
Kottwitz, Invent. Math. 108 (1992), §1, `ξ` for the coefficient representation of `G(ℝ)` and
`m(π)` for the multiplicity of an automorphic representation `π` in the discrete spectrum.
Matsushima's formula for `S_K` (printed p. 655; Borel–Wallach VII.5.2) gives
`∑_i (-1)^i dim W^i_{S_K}(π_f) = ∑_{π_∞} m(π_f ⊗ π_∞) ep(π_∞ ⊗ ξ)`, the sum running over the
irreducible admissible representations `π_∞` of `G(ℝ)`, with
`ep(π_∞ ⊗ ξ) = ∑_i (-1)^i dim H^i(𝔤, K_∞; π_∞ ⊗ ξ)`. Let `Π_∞` be the set of irreducible
admissible representations of `G(ℝ)` with the central and infinitesimal characters of the
contragredient of `ξ`, `Π_∞⁰ ⊆ Π_∞` its discrete-series `L`-packet, and `f_∞` the product of
`(-1)^{dim S_K}` and a pseudo-coefficient of one chosen member of `Π_∞⁰`. Then `tr π_∞(f_∞)` is
an integer for every `π_∞ ∈ Π_∞`, so `a(π_f) = ∑_{π_∞ ∈ Π_∞} m(π_f ⊗ π_∞) tr π_∞(f_∞)` is an
integer (printed p. 657). Lemma 4.2 (printed p. 660, proved on p. 661) gives
`a(π_f) = ∑_{π_∞} m(π_f ⊗ π_∞) N_∞⁻¹ ep(π_∞ ⊗ ξ)`: the trace formula has equal spectral sides
for `f_∞` and for the average `f̄_∞` of the signed pseudo-coefficients of the members of
`Π_∞⁰`, and Lemma 3.2 (printed p. 659) evaluates `tr π_∞(f̄_∞) = N_∞⁻¹ ep(π_∞ ⊗ ξ)` with
`N_∞ = |Π_∞⁰| · |π_0(G(ℝ)/Z(ℝ))|`. So the alternating sum for `S_K` is `N_∞ · a(π_f)`.
The complex points of the PEL moduli space `X_U` of the Harris tower are the disjoint union of
`|ker¹(ℚ, G)|` copies of `S_K(ℂ)`, compatibly with the Hecke action and the coefficient sheaves
(Kottwitz, J. Amer. Math. Soc. 5 (1992), §8, printed p. 400; Harris–Taylor III.1, printed
p. 92), which multiplies the alternating sum by `|ker¹(ℚ, G)|`. For the Harris signatures,
`(n - 1, 1)` at the distinguished real place and definite at the others, `|Π_∞⁰| = n`; when
`3 ≤ n` or there is a second real place, the signature at some real place is not balanced, so
the common similitude factor of every element of `G(ℝ)` is positive, `G(ℝ)/Z(ℝ)` is connected and `N_∞ = n`, so `a = |ker¹(ℚ, G)| · a(π_f)`. The
comparison of Betti and `λ`-adic cohomology, compatible with the Hecke action and with
extension of coefficients, makes the dimensions of the multiplicity spaces independent of
`λ`. -/
def CMHarrisKottwitzEulerCharacteristicStatement : Prop :=
  ∀ (_hdiv : ∀ a : A, a ≠ 0 → IsUnit a)
    (_hn : 3 ≤ n ∨ ∃ τ, τ ≠ C.distinguished)
    (_hρ : Representation.IsIrreducible (LinearEquiv.automorphismGroup.toLinearMapMonoidHom.comp
      (ρ.act (AlgebraicClosure K))))
    {V : Type} [AddCommGroup V] [Module K V]
    (πf : Representation K D.rationalInvolution.FiniteAdelicPoints V)
    (_hadm : Langlands.IsAdmissible πf)
    (_hirr : Representation.IsIrreducible
      ((Module.End.baseChangeHom K (AlgebraicClosure K) V).toMonoidHom.comp πf))
    (_hfix : fixedVectors πf (inverseOpposite U.obj).subgroup ≠ ⊥),
  ∃ a : ℤ, ∀ (ℓ : Global.FinitePlace ℚ) [derivedInstances(ℓ)]
      [HasDerivedCategory.{wR} (ModuleCat.{0} (HarrisCoefficientIntegers K ℓ))]
      (lam : FinitePlacesAbove K ℓ),
      ∑ i : Fin (2 * (n - 1) + 1), (-1 : ℤ) ^ i.val *
          (Module.finrank (FiniteCompletion K lam.1) (heckeMultiplicity(i.val)).V : ℤ) =
        (n : ℤ) * a

end Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel
