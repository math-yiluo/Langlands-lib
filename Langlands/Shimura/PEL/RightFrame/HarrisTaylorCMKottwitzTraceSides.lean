import Langlands.Shimura.PEL.RightFrame.HarrisTaylorCMKottwitzMatchedHeckeTrace
import Langlands.Shimura.PEL.HarrisKottwitzGeometricSide
import Langlands.GroupScheme.Rational.NumberFieldHasseKernel

/-! # The geometric and spectral sides of Kottwitz's (5.1)–(5.3) on the Harris CM tower

Kottwitz (*On the λ-adic representations associated to some simple Shimura varieties*, Invent.
Math. 108 (1992), §§4–5, printed pp. 660–663) compares the Lefschetz number of a Hecke
correspondence twisted by a power of Frobenius with the trace of the Hecke element times the
spherical function `f_j` through the geometric side of the trace formula (4.1) on the compact
quotient `G(ℚ) A_G(ℝ)⁰ \ G(𝔸)`. This module states the two halves of that comparison on the
Harris CM tower, for the test function `f_∞ ⊗ (h * (f_j ⊗ 1_{K^{p₀}}))` on
`A_G(ℝ)⁰ \ G(𝔸) = G₁ × G(𝔸_f)` (`Langlands.Shimura.KottwitzGlobal`; in the Harris CM setting
`A_G(ℝ)⁰` is the group of positive real scalars). The geometric side is written
`∑_γ vol(Γ_γ \ C_γ) O_γ(f)`, with `C_γ` the centralizer of `γ` in `G₁ × G(𝔸_f)` and `Γ_γ` its
intersection with the image of `G(ℚ)`. Both propositions assume that `A` is a division algebra,
so `G/A_G` is anisotropic and `A_{G_γ} = A_G` for every semisimple `γ ∈ G(ℚ)`; rescaling the
real component identifies `Γ_γ \ C_γ` with `G_γ(ℚ) \ G_γ(𝔸)¹`, and for Tamagawa measures the
volume is Kottwitz's `τ(G_γ)`.

* `RightFrame.CMHarrisKottwitzLefschetzGeometricSideStatement`: the point count (5.1), the
  passage (5.2) to the global stable sum and the pseudo-stabilization Lemma 4.1. The Lefschetz
  number is `|ker¹(ℚ, G)|` times the geometric side of (4.1), for an archimedean function with
  Kottwitz's stable orbital integrals (Lemma 3.1).
* `RightFrame.CMHarrisKottwitzSpectralSideStatement`: the trace formula (4.1), Lemma 3.2 and
  Matsushima's formula. The alternating trace of `h ∘ f` on the level cohomology is
  `N · |ker¹(ℚ, G)|` times the geometric side, for an archimedean function with the traces
  `ep(π_∞ ⊗ ξ) / N` of Lemma 3.2 and Kottwitz's stable orbital integrals.

See `HarrisTaylorCMKottwitzTraceSides.md`.
-/

noncomputable section

universe wS wR

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite Polynomial
open scoped TensorProduct
open MeasureTheory

set_option autoImplicit false
set_option quotPrecheck false

namespace Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel.RightFrame

open NumberField _root_.Algebra Langlands.AbelianScheme HarrisPolarizedWeilLevel
open Langlands.AlgebraicGeometry.Picard Langlands.Scheme.Modules
open Langlands.Shimura.Coefficients Langlands.Geometry
open Langlands.Global AdelicFunctoriality
open Langlands.Shimura.CompactOpenLevel Langlands.Shimura.RestrictedLevelColimit
open Langlands.Shimura.SmallLevelGaloisTower
open Langlands.Shimura.IsotypicGaloisAction
open Langlands.Shimura.ContinuousIsotypicGaloisRepresentation
open Langlands.GaloisRepresentation (chosenClosureEmbedding padicAlgClComplexEquiv
  coefficientCompletionEmbedding geometricFrobeniusLift)
open Langlands.Shimura.DecompositionGroupAction (geometricFrobenius localRestriction)
open Langlands.Shimura.LevelHecke (LevelHeckeAlgebra heckeModelExtendScalars)
open Langlands.Shimura.HeckeMultiplicityGaloisRepresentation (fixedVectorsHeckeMap)
open Langlands.Shimura.KottwitzUnramified (UnramifiedChart LocalPoints SqrtPrime)
open Langlands.Shimura.KottwitzDual (IsKottwitzFramePolynomial)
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
/-- Harris's CM-type section `Φ`. -/
local notation "Φ" => harrisCMSection E (algebraMap L F) τ₀

set_option hygiene false in
local notation "hΦ" => isCMSection_harrisCMSection E (algebraMap L F) τ₀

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
/-- The ordinary level `K_U` of `U`. -/
local notation "KU" => (inverseOpposite U.obj).subgroup

set_option hygiene false in
/-- The tower `H^i(S, W)_λ` with its actions of `GG(A_f)` and `Gal(F̄/F)`. -/
local notation "tower(" i ")" => cmHarrisLambdaTowerCohomology D C preservation composition
  unitCoherence associativity comparison symmetry stability square universality
  dualityNaturality polarizationStability compatibility h htor q ℓ ρ existence geometry hRigid
  lam i

set_option hygiene false in
/-- The tower `H^i(S, W)_λ ⊗_{K_λ} M`. -/
local notation "towerScalars(" i ", " M ")" => cmHarrisLambdaTowerExtendScalars D C preservation
  composition unitCoherence associativity comparison symmetry stability square universality
  dualityNaturality polarizationStability compatibility h htor q ℓ ρ existence geometry
  hRigid lam i M

set_option hygiene false in
/-- The vectors `N^i_λ` of `H^i(S, W)_λ ⊗_{K_λ} K_λ` fixed by the ordinary level of `U`. -/
local notation "towerFixed(" i ")" =>
  fixedVectors (towerScalars(i, FiniteCompletion K lam.1)).V.representation KU

set_option hygiene false in
/-- The chosen geometric Frobenius element of `Gal(F̄/F)` at the place `v` of `F`. -/
local notation "frobAt(" v ")" =>
  localRestriction v (chosenClosureEmbedding (NumberField.FinitePlace.embedding (K := F) v))
    (geometricFrobeniusLift v)

set_option hygiene false in
/-- The place `v` of `F` determined by `θ`, via `Φ τ₁ : F → ℂ`. -/
local notation "vθ" => (harrisPlace p₀ θ (Φ C.distinguished)).1

set_option hygiene false in
local notation "heckeGaloisTrace(" i ", " s ", " c ", " γ ")" =>
  cmHarrisTowerFixedHeckeGaloisTrace D C preservation composition unitCoherence associativity
    comparison symmetry stability square universality dualityNaturality polarizationStability
    compatibility h htor q ρ existence geometry hRigid U ℓ lam i s c γ

set_option hygiene false in
local notation "localTrace(" i ", " s ", " c ", " hs ", " f ")" =>
  cmHarrisTowerFixedHeckeLocalTrace D C preservation composition unitCoherence associativity
    comparison symmetry stability square universality dualityNaturality polarizationStability
    compatibility h htor q ρ existence geometry hRigid U ℓ lam i s c hs f

set_option hygiene false in
/-- The Hecke element `h = ∑_{g ∈ s} c(g) [K_U g K_U]` over `K_λ`. -/
local notation "heckeElement(" s ", " c ")" =>
  levelHeckeCombination (inverseOpposite U.obj) (FiniteCompletion K lam.1) s c

set_option hygiene false in
/-- The finite-adelic test function `h * (f ⊗ 1_{K^{p₀}})`, with values sent to `ℂ` by `ι`. -/
local notation "finiteTest(" ι ", " s ", " c ", " f ")" =>
  KottwitzGlobal.heckeConvolution ι heckeElement(s, c)
    (KottwitzGlobal.splitLocalTest D.rationalInvolution p₀ Kaway f)

set_option hygiene false in
/-- `|ker¹(ℚ, G)|` for the rational similitude group `G`. -/
local notation "hasseKernelCard" =>
  ((Nat.card (Langlands.GroupScheme.NumberFieldHasseKernel ℚ D.rationalGroupScheme) : ℕ) : ℂ)

/-! ## The Lefschetz number and the geometric side -/

set_option linter.unusedVariables false in
/-- **Kottwitz (1992), (5.1), (5.2) and Lemma 4.1: the Lefschetz number is the geometric side.**
Assume that every nonzero element of `A` is a unit, that `3 ≤ n` or there is a real place
other than the distinguished one, and that `ρ` is irreducible over `K̄`. For every Hecke element
`h = ∑_{g ∈ s} c(g) [K_U g K_U]` over `K` there is a finite set `S` of primes with the
following property. Let `p₀ ∉ S` be a prime unramified in `F`, `c'` an unramified chart at `p₀`
whose level `L_p` gives `K_U = L_p × K^{p₀}`, `θ : ℂ → ℚ̄_{p₀}`, `j > 0`, `T` a test datum of
degree `j` and `B` a spherical base change for `T` with
`KottwitzLocal.StableOrbitalMatchingIdentity B`, and `λ` a coefficient place above `ℓ ≠ p₀`.
Let `ι : K_λ → ℂ` be a field embedding, which makes `ξ = ℂ ⊗_K W` a complex coefficient system,
let `μ₁` be a Haar measure on `G₁`, and let `f_∞` be the average of a nonempty family of real
test functions, transforming under the positive scalars by the central character `χ` of `ξ`,
whose stable orbital integrals for `μ₁` are those of Kottwitz's Lemma 3.1
(`KottwitzReal.HasStableOrbitalValues`). Then there are a Haar measure `μ_H` on
`A_G(ℝ)⁰ \ G(𝔸) = G₁ × G(𝔸_f)`, the product of `μ₁` and the Haar measure of `G(𝔸_f)` giving
`K_U` volume one, and representatives and measures for the geometric side of the trace formula
(4.1) of `f_∞ ⊗ φ`, where `φ = h * (f_j ⊗ 1_{K^{p₀}})` with `f_j = B.fj`, such that
`ι(∑_{i ≤ 2(n - 1)} (-1)^i tr(h_λ ∘ Φ_v^j | N^i_λ)) =
|ker¹(ℚ, G)| · ∑_γ vol(Γ_γ \ C_γ) O_γ(f_∞ ⊗ φ)`,
where `Φ_v` is the chosen geometric Frobenius at the place `v = vθ` of `F` above `p₀`.

This is Kottwitz's passage from the Lefschetz number to the left side of (4.1) (printed
pp. 658–662). For a single copy `S_K` of the canonical model, (5.1) is the expression of the
Lefschetz number by Kottwitz triples; Lemma 3.1 and the matching turn it into the global stable
sum (5.2) `τ(G) ∑_{γ₀} SO_{γ₀}(h^{p₀} f_j f_∞)`, which Lemma 4.1 identifies with the left side
of (4.1). The moduli scheme of the Harris tower is the disjoint union of `|ker¹(ℚ, G)|` copies of
the canonical model (Kottwitz, *Points on some Shimura varieties over finite fields*, J. Amer.
Math. Soc. 5 (1992), §8, printed p. 400, and the full and single-copy counts (19.5) and (19.6),
printed p. 442), which gives the factor `|ker¹(ℚ, G)|`. Outside `S`, `h = h^{p₀} ⊗ 1_{L_p}` and
`φ = h^{p₀} ⊗ f_j`. -/
def CMHarrisKottwitzLefschetzGeometricSideStatement : Prop :=
  ∀ (_hdiv : ∀ a : A, a ≠ 0 → IsUnit a)
    (_hn : 3 ≤ n ∨ ∃ τ, τ ≠ C.distinguished)
    (_hρ : Representation.IsIrreducible (LinearEquiv.automorphismGroup.toLinearMapMonoidHom.comp
      (ρ.act (AlgebraicClosure K))))
    (s : Finset D.rationalInvolution.FiniteAdelicPoints)
    (c : D.rationalInvolution.FiniteAdelicPoints → K),
  ∃ S : Finset ℕ, ∀ (p₀ : ℕ) [Fact p₀.Prime], p₀ ∉ S →
    KottwitzUnramified.IsUnramifiedAt (rationalPrimePlace p₀) F →
    ∀ (c' : UnramifiedChart D.toSecondKindInvolution (rationalPrimePlace p₀) n)
      (Kaway : Subgroup (D.rationalInvolution.PrimeToPoints p₀))
      (hsplit : (inverseOpposite U.obj).subgroup.map
          (D.rationalInvolution.finiteAdelicPointsSplit p₀
            (Fact.out : p₀.Prime).ne_zero).toMulEquiv.toMonoidHom =
        (c'.level.comap (D.rationalInvolution.dividingLocalMap p₀
          ⟨rationalPrimePlace p₀, natCast_mem_rationalPrimePlace p₀⟩).toMonoidHom).prod Kaway)
      (θ : ℂ →+* PadicAlgCl p₀) (j : ℕ), 0 < j →
      ∀ (T : KottwitzLocal.TestDatum.{0, 0, 0, 0} c' θ C.hodgeFunction j)
        (B : KottwitzLocal.SphericalBaseChange hΦ T),
        KottwitzLocal.StableOrbitalMatchingIdentity B →
        ∀ (ℓ : Global.FinitePlace ℚ) [derivedInstances(ℓ)]
          [HasDerivedCategory.{wR} (ModuleCat.{0} (HarrisCoefficientIntegers K ℓ))]
          (lam : FinitePlacesAbove K ℓ), ℓ ≠ rationalPrimePlace p₀ →
          ∀ ι : FiniteCompletion K lam.1 →+* ℂ,
            letI : _root_.Algebra K ℂ :=
              (ι.comp (algebraMap K (FiniteCompletion K lam.1))).toAlgebra
            ∀ (χ : Subgroup.center (D.rationalInvolution.Points ℝ) →* ℂˣ)
              (μ₁ : Measure (KottwitzReal.normOne D.rationalInvolution)) [μ₁.IsHaarMeasure]
              (m : ℕ) (fInf : Fin m → KottwitzReal.TestFunction D.rationalInvolution χ),
              KottwitzReal.HasCentralCharacter D.rationalInvolution
                (D.coefficientRepresentation ρ) χ →
              0 < m →
              KottwitzReal.HasStableOrbitalValues D C ρ μ₁ (KottwitzReal.packetAverage D fInf) →
              ∃ μH : Measure (KottwitzGlobal.QuotientPoints D.rationalInvolution),
                KottwitzGlobal.IsProductHaar D.rationalInvolution μ₁ KU μH ∧
                ∃ Γ : KottwitzGlobal.GeometricSide D.rationalInvolution μH
                    (KottwitzReal.packetAverage D fInf) finiteTest(ι, s, c, B.fj),
                  ι (∑ i : Fin (2 * (n - 1) + 1), (-1 : FiniteCompletion K lam.1) ^ i.val *
                      heckeGaloisTrace(i.val, s, c, frobAt(vθ) ^ j)) =
                    hasseKernelCard * Γ.value

/-! ## The trace formula, Lemma 3.2 and Matsushima's formula -/

set_option linter.unusedVariables false in
/-- **Kottwitz (1992), (4.1), Lemma 3.2 and Matsushima's formula: the spectral side.** Assume
that every nonzero element of `A` is a unit. Let `h = ∑_{g ∈ s} c(g) [K_U g K_U]` be a Hecke
element over `K`, `p₀` a prime at which the level splits as `K_U = L_p × K^{p₀}`,
`f ∈ H(G(ℚ_{p₀}), L_p)` a rational bi-`L_p`-invariant Hecke element for the compact open
subgroup `L_p`, `λ` a coefficient place of `K` and `ι : K_λ → ℂ` a field
embedding, which makes `ξ = ℂ ⊗_K W` a complex coefficient system with central character `χ`.
Let `μ₁` be a Haar measure on `G₁`, `N > 0`, and `f_∞` the average of a nonempty family of real
test functions transforming under the positive scalars by `χ`, with Kottwitz's stable orbital
integrals for `μ₁` (`KottwitzReal.HasStableOrbitalValues`, Lemma 3.1) and with
`tr π_∞(f_∞) = N⁻¹ ∑_i (-1)^i dim H^i(𝔤, K_∞; π_∞ ⊗ ξ)` for every irreducible admissible
`π_∞` with central character `χ⁻¹` (Lemma 3.2 with `N = N_∞`). Then for every Haar measure
`μ_H` on `G₁ × G(𝔸_f)` that is the product of `μ₁` and the Haar measure giving `K_U` volume one,
and every choice of representatives and measures for the geometric side of the trace formula
(4.1) of `f_∞ ⊗ φ` with `φ = h * (f ⊗ 1_{K^{p₀}})`,
`ι(∑_{i ≤ 2(n - 1)} (-1)^i tr(h_λ ∘ f | N^i_λ)) =
N · |ker¹(ℚ, G)| · ∑_γ vol(Γ_γ \ C_γ) O_γ(f_∞ ⊗ φ)`.

The trace formula (4.1) turns the geometric side into `∑_π m(π) tr π(f_∞ ⊗ φ)`, over the
automorphic representations `π` of `G(𝔸)` with central character `χ⁻¹` on `A_G(ℝ)⁰`. Averaging
`f_∞` against `χ⁻¹` over the compact part of `Z(ℝ)` preserves its stable orbital integrals, hence
the geometric side by Lemma 4.1, and the traces of the `π` with central character `χ⁻¹` on all
of `Z(ℝ)`, and kills the traces of the other `π`; so the sum of the contributions of the other
`π` vanishes. Lemma 3.2 and Matsushima's formula for one copy of the canonical model (printed
pp. 655, 659–663), with the `|ker¹(ℚ, G)|` copies in the moduli scheme of the Harris tower
(Harris–Taylor, III.1, printed p. 92, and III.2, printed p. 103), identify `N · |ker¹(ℚ, G)|`
times the remaining sum with the left side. -/
def CMHarrisKottwitzSpectralSideStatement : Prop :=
  ∀ (_hdiv : ∀ a : A, a ≠ 0 → IsUnit a)
    (s : Finset D.rationalInvolution.FiniteAdelicPoints)
    (c : D.rationalInvolution.FiniteAdelicPoints → K)
    (p₀ : ℕ) [Fact p₀.Prime]
    {Lp : Subgroup (D.rationalInvolution.Points (FiniteCompletion ℚ (rationalPrimePlace p₀)))}
    (Kaway : Subgroup (D.rationalInvolution.PrimeToPoints p₀))
    (hsplit : (inverseOpposite U.obj).subgroup.map
        (D.rationalInvolution.finiteAdelicPointsSplit p₀
          (Fact.out : p₀.Prime).ne_zero).toMulEquiv.toMonoidHom =
      (Lp.comap (D.rationalInvolution.dividingLocalMap p₀
        ⟨rationalPrimePlace p₀, natCast_mem_rationalPrimePlace p₀⟩).toMonoidHom).prod Kaway)
    (f : LevelHeckeAlgebra ℚ Lp)
    (ℓ : Global.FinitePlace ℚ) [derivedInstances(ℓ)]
    [HasDerivedCategory.{wR} (ModuleCat.{0} (HarrisCoefficientIntegers K ℓ))]
    (lam : FinitePlacesAbove K ℓ) (ι : FiniteCompletion K lam.1 →+* ℂ),
    letI : _root_.Algebra K ℂ := (ι.comp (algebraMap K (FiniteCompletion K lam.1))).toAlgebra
    ∀ (χ : Subgroup.center (D.rationalInvolution.Points ℝ) →* ℂˣ)
      (μ₁ : Measure (KottwitzReal.normOne D.rationalInvolution)) [μ₁.IsHaarMeasure]
      (m : ℕ) (fInf : Fin m → KottwitzReal.TestFunction D.rationalInvolution χ) (N : ℕ),
      KottwitzReal.HasCentralCharacter D.rationalInvolution (D.coefficientRepresentation ρ) χ →
      0 < m → 0 < N →
      KottwitzReal.HasStableOrbitalValues D C ρ μ₁ (KottwitzReal.packetAverage D fInf) →
      (∀ P : KottwitzReal.RealRepresentation.{0, 0, 0, 0} D C,
        KottwitzReal.HasCentralCharacter D.rationalInvolution P.linearAction χ⁻¹ →
        P.HasTrace μ₁ (KottwitzReal.packetAverage D fInf)
          (KottwitzReal.eulerPoincare D C ρ P / (N : ℂ))) →
      ∀ (μH : Measure (KottwitzGlobal.QuotientPoints D.rationalInvolution)),
        KottwitzGlobal.IsProductHaar D.rationalInvolution μ₁ KU μH →
        ∀ Γ : KottwitzGlobal.GeometricSide D.rationalInvolution μH
            (KottwitzReal.packetAverage D fInf) finiteTest(ι, s, c, f),
          ι (∑ i : Fin (2 * (n - 1) + 1), (-1 : FiniteCompletion K lam.1) ^ i.val *
              localTrace(i.val, s, c, hsplit, f)) =
            (N : ℂ) * hasseKernelCard * Γ.value

end Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel.RightFrame
