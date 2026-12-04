import Langlands.Shimura.PEL.RightFrame.HarrisTaylorCMKottwitzHeckeTraceReduction
import Langlands.Shimura.Unitary.KottwitzChartStableMatching

/-! # Kottwitz's (5.1)–(5.5) on a family of charts, with the stable orbital matching

In *On the λ-adic representations associated to some simple Shimura varieties* (Invent. Math.
108 (1992), §5, printed pp. 661–663), Kottwitz passes from the point count (5.1) to the global
stable sum (5.2) by Lemma 3.1 and a signed local identity at the prime `p₀`: for every
semisimple `γ_p ∈ G(ℚ_{p₀})`, the stable orbital integral `SO_{γ_p}(f_j)` equals the sum of the
signed twisted orbital integrals `e(δ) TO_δ(φ_j)` over the twisted conjugacy classes `δ` in the
norm fibre of `γ_p` (the fundamental lemma for `φ_j` and `f_j`, foot of p. 662). This module
carries that local identity as a hypothesis:

* `RightFrame.CMHarrisKottwitzMatchedHeckeFrobeniusTraceStatement`: the identity of
  `RightFrame.CMHarrisKottwitzHeckeFrobeniusTraceStatement`, for the spherical base changes `B`
  with `KottwitzLocal.StableOrbitalMatchingIdentity B`. It is Kottwitz's passage from (5.1)
  through (5.2) to (5.3), with the local identity behind (5.2) supplied.
* `RightFrame.cmHarrisKottwitzMatchedHeckeFrobeniusTrace_of_frobeniusTrace`: the identity for
  every spherical base change implies the matched identity.
* `RightFrame.CMHarrisKottwitzHeckeTraceOnStatement 𝒢`: the statement
  `RightFrame.CMHarrisKottwitzHeckeTraceStatement` with its chart clause restricted to the
  charts of a family `𝒢` (`KottwitzLocal.ChartFamily`).
* `RightFrame.cmHarrisKottwitzHeckeTraceOn_all_iff`: for the family of all charts, the
  statement on `𝒢` is `RightFrame.CMHarrisKottwitzHeckeTraceStatement`.
* `RightFrame.cmHarrisKottwitzHeckeTraceOn_of_inputs`: the statement on `𝒢` follows from the
  semisimple Hecke model, the matched Hecke–Frobenius identity, the spectral isolation
  `RightFrame.CMHarrisKottwitzSpectralIsolationStatement`, the two local existence statements,
  Kottwitz's local trace identity, the matching on `𝒢` (`KottwitzLocal.StableOrbitalMatchingOn`)
  and `KottwitzLocal.ChartFamily.IsInfinite 𝒢`. The auxiliary place lies above a prime at which
  `𝒢` contains every chart.
* `RightFrame.cmHarrisKottwitzHeckeTrace_of_matchedInputs`: with the matching at every chart,
  the same inputs give `RightFrame.CMHarrisKottwitzHeckeTraceStatement`.

See `HarrisTaylorCMKottwitzMatchedHeckeTrace.md`.
-/

noncomputable section

universe wS wR

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite Polynomial
open scoped TensorProduct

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

/-- The prime number of a finite place of `ℚ`. -/
private theorem primesEquiv_rationalPrimePlace (p : ℕ) [Fact p.Prime] :
    ((Rat.HeightOneSpectrum.primesEquiv (rationalPrimePlace p) : Nat.Primes) : ℕ) = p := by
  unfold rationalPrimePlace
  exact congrArg Subtype.val (Rat.HeightOneSpectrum.primesEquiv.apply_symm_apply _)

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
local notation "heckeTraceAt(" s ", " c ", " v ", " a' ", " P ")" =>
  CMHarrisKottwitzHeckeTraceAt D C preservation composition unitCoherence associativity
    comparison symmetry stability square universality dualityNaturality polarizationStability
    compatibility h htor q ρ existence geometry hRigid U ℓ lam s c v a' P

set_option hygiene false in
local notation "localTrace(" i ", " s ", " c ", " hs ", " f ")" =>
  cmHarrisTowerFixedHeckeLocalTrace D C preservation composition unitCoherence associativity
    comparison symmetry stability square universality dualityNaturality polarizationStability
    compatibility h htor q ρ existence geometry hRigid U ℓ lam i s c hs f

/-! ## The Hecke–Frobenius identity with the matching supplied -/

set_option linter.unusedVariables false in
/-- **Kottwitz (1992), (5.1) through (5.3) with the local identity behind (5.2) supplied.** The
identity of `RightFrame.CMHarrisKottwitzHeckeFrobeniusTraceStatement`, for the spherical base
changes `B` whose functions `φ_j` and `f_j` satisfy the signed local identity
`KottwitzLocal.StableOrbitalMatchingIdentity B`. Assume that every nonzero element of `A` is a
unit, that `3 ≤ n` or there is a real place other than the distinguished one, and that `ρ` is
irreducible over `K̄`. For every Hecke element `h = ∑_{g ∈ s} c(g) [K_U g K_U]` over `K` there
is a finite set `S` of primes with the following property. Let `p₀ ∉ S` be a prime unramified
in `F`, `c'` an unramified chart at `p₀` whose level `L_p` gives `K_U = L_p × K^{p₀}`,
`θ : ℂ → ℚ̄_{p₀}`, `j > 0`, `T` a test datum of degree `j` and `B` a spherical base change for
`T` with `StableOrbitalMatchingIdentity B`. Then for every coefficient place `λ` above
`ℓ ≠ p₀`,
`n · ∑_{i ≤ 2(n - 1)} (-1)^i tr(h_λ ∘ Φ_v^j | N^i_λ) =
∑_{i ≤ 2(n - 1)} (-1)^i tr(h_λ ∘ f_j | N^i_λ)`,
where `Φ_v` is the chosen geometric Frobenius at the place `v = vθ` of `F` above `p₀` and
`f_j = B.fj` acts through `G(ℚ_{p₀}) → G(𝔸_f)` (`cmHarrisTowerFixedHeckeLocalTrace`).

The alternating sum on the left, before multiplication by `n`, is the Lefschetz number of `h`
twisted by `Φ_v^j`. Kottwitz's point count (5.1) writes it as a sum over representatives `γ₀`
of the stable conjugacy classes in `G(ℚ)` and over pairs `(γ, δ)` of signs, volumes and
`O_γ(h^{p₀}) TO_δ(φ_j)`. The hypothesis `StableOrbitalMatchingIdentity B` is the signed local
identity: at every semisimple `γ_p ∈ G(ℚ_{p₀})`, `SO_{γ_p}(f_j)` is the sum of `e(δ) TO_δ(φ_j)`
over the twisted conjugacy classes `δ` whose norm is conjugate to `γ_p` (foot of p. 662 and
head of p. 663). Lemma 3.1 and this identity give the global stable sum (5.2)
`τ(G) ∑_{γ₀} SO_{γ₀}(h^{p₀} f_j f_∞)` over representatives `γ₀` of the rational stable
conjugacy classes. Lemma 4.1 and the trace formula (4.1) give (5.3)
`∑_π m(π) tr π(h^{p₀} f_j f_∞)`. Lemma 3.2 and Matsushima's formula then give the right side,
with Kottwitz's archimedean factor `N_∞ = n` for the Harris signatures as in
`RightFrame.CMHarrisKottwitzHeckeFrobeniusTraceStatement` (printed pp. 659, 661–663). -/
def CMHarrisKottwitzMatchedHeckeFrobeniusTraceStatement : Prop :=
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
          (n : FiniteCompletion K lam.1) *
              ∑ i : Fin (2 * (n - 1) + 1), (-1 : FiniteCompletion K lam.1) ^ i.val *
                heckeGaloisTrace(i.val, s, c, frobAt(vθ) ^ j) =
            ∑ i : Fin (2 * (n - 1) + 1), (-1 : FiniteCompletion K lam.1) ^ i.val *
              localTrace(i.val, s, c, hsplit, B.fj)

/-- **The identity for every base change gives the matched identity.**
`RightFrame.CMHarrisKottwitzHeckeFrobeniusTraceStatement`, which asserts the identity for every
spherical base change `B`, implies
`RightFrame.CMHarrisKottwitzMatchedHeckeFrobeniusTraceStatement`, which asserts it only for the
`B` with `KottwitzLocal.StableOrbitalMatchingIdentity B`, with the same finite set `S`. -/
theorem cmHarrisKottwitzMatchedHeckeFrobeniusTrace_of_frobeniusTrace
    (hfrob : CMHarrisKottwitzHeckeFrobeniusTraceStatement.{wS, wR} D C preservation composition
      unitCoherence associativity comparison symmetry stability square universality
      dualityNaturality polarizationStability compatibility h htor q ρ existence geometry hRigid
      U) :
    CMHarrisKottwitzMatchedHeckeFrobeniusTraceStatement.{wS, wR} D C preservation composition
      unitCoherence associativity comparison symmetry stability square universality
      dualityNaturality polarizationStability compatibility h htor q ρ existence geometry hRigid
      U := by
  intro hdiv hn hρ s c
  obtain ⟨S, hS⟩ := hfrob hdiv hn hρ s c
  refine ⟨S, ?_⟩
  intro p₀ _ hp hunr c' Kaway hsplit θ j hj T B _
  exact hS p₀ hp hunr c' Kaway hsplit θ j hj T B


/-! ## The target on a family of charts -/

set_option linter.unusedVariables false in
/-- **Kottwitz's (5.1)–(5.5) for the Hecke-projected cohomology, on a family of charts.** The
statement `RightFrame.CMHarrisKottwitzHeckeTraceStatement` with the hypothesis `𝒢 p₀ c'` added
to its chart clause after the chart `c'`, for a family `𝒢` of unramified charts
(`KottwitzLocal.ChartFamily`). Under the hypotheses of
`RightFrame.CMHarrisKottwitzFixedVectorPowerTraceStatement`, for every isolating Hecke function
`h = ∑_{g ∈ s} c(g) [K_U g K_U]` for `π_f` with set `S₁`
(`IsCMHarrisKottwitzIsolatingHeckeDatum`), there are an integer `a` and a finite set `S` of
primes such that:

* for every coefficient place `λ` above `ℓ` and every finite set `T` of finite places of `ℚ`,
  there are a place `p ∉ T` with `p ≠ ℓ`, a place `v` of `F` above `p` and a monic `P` of
  positive degree with nonzero constant term with `CMHarrisKottwitzHeckeTraceAt` at `v`;
* at every prime `p₀ ∉ S` unramified in `F`, for every unramified chart `c'` at `p₀` in the
  family `𝒢` whose level `L_p` gives `K_U = L_p × K^{p₀}`, every factorization
  `π_f ≅ π_{p₀} ⊗ π^{p₀}`, every `θ : ℂ → ℚ̄_{p₀}`, every right-frame Kottwitz polynomial `P` of
  `π_{p₀}` (`IsKottwitzFramePolynomial`) at `v = vθ` and every coefficient place above
  `ℓ ≠ p₀`, `CMHarrisKottwitzHeckeTraceAt` holds at `vθ` with `a` and `P`. -/
def CMHarrisKottwitzHeckeTraceOnStatement
    (𝒢 : KottwitzLocal.ChartFamily D.toSecondKindInvolution n) : Prop :=
  ∀ (_hdiv : ∀ a : A, a ≠ 0 → IsUnit a)
    (_hn : 3 ≤ n ∨ ∃ τ, τ ≠ C.distinguished)
    (_hρ : Representation.IsIrreducible (LinearEquiv.automorphismGroup.toLinearMapMonoidHom.comp
      (ρ.act (AlgebraicClosure K))))
    {V : Type} [AddCommGroup V] [Module K V]
    (πf : Representation K D.rationalInvolution.FiniteAdelicPoints V)
    (_hadm : Langlands.IsAdmissible πf)
    (_hirr : Representation.IsIrreducible
      ((Module.End.baseChangeHom K (AlgebraicClosure K) V).toMonoidHom.comp πf))
    (_hfix : fixedVectors πf (inverseOpposite U.obj).subgroup ≠ ⊥)
    (s : Finset D.rationalInvolution.FiniteAdelicPoints)
    (c : D.rationalInvolution.FiniteAdelicPoints → K) (S₁ : Finset ℕ)
    (_hiso : IsCMHarrisKottwitzIsolatingHeckeDatum.{wS, wR} D C preservation composition
      unitCoherence associativity comparison symmetry stability square universality
      dualityNaturality polarizationStability compatibility h htor q ρ existence geometry hRigid
      U πf s c S₁),
  ∃ (a : ℤ) (S : Finset ℕ),
    (∀ (ℓ : Global.FinitePlace ℚ) [derivedInstances(ℓ)]
      [HasDerivedCategory.{wR} (ModuleCat.{0} (HarrisCoefficientIntegers K ℓ))]
      (lam : FinitePlacesAbove K ℓ) (T : Finset (Global.FinitePlace ℚ)),
      ∃ (p : Global.FinitePlace ℚ) (v : FinitePlacesAbove F p), p ∉ T ∧ ℓ ≠ p ∧
        ∃ P : Polynomial K, P.Monic ∧ 0 < P.natDegree ∧ P.eval 0 ≠ 0 ∧
          heckeTraceAt(s, c, v.1, a, P)) ∧
    ∀ (p₀ : ℕ) [Fact p₀.Prime], p₀ ∉ S →
      KottwitzUnramified.IsUnramifiedAt (rationalPrimePlace p₀) F →
      ∀ c' : UnramifiedChart D.toSecondKindInvolution (rationalPrimePlace p₀) n,
      𝒢 p₀ c' →
      (∃ Kaway : Subgroup (D.rationalInvolution.PrimeToPoints p₀),
        (inverseOpposite U.obj).subgroup.map
            (D.rationalInvolution.finiteAdelicPointsSplit p₀
              (Fact.out : p₀.Prime).ne_zero).toMulEquiv.toMonoidHom =
          (c'.level.comap (D.rationalInvolution.dividingLocalMap p₀
            ⟨rationalPrimePlace p₀, natCast_mem_rationalPrimePlace p₀⟩).toMonoidHom).prod
            Kaway) →
      ∀ πp : SmoothRep.{0, 0, 0} K (LocalPoints D.toSecondKindInvolution (rationalPrimePlace p₀)),
      (∃ πaway : Rep.{0} K (D.rationalInvolution.PrimeToPoints p₀),
        Nonempty (πf.Equiv (Representation.tprod
          (πp.representation.comp
            (D.rationalInvolution.finiteLocalMap (rationalPrimePlace p₀)).toMonoidHom)
          (πaway.ρ.comp ((MonoidHom.snd _ _).comp
            (D.rationalInvolution.finiteAdelicPointsSplit p₀
              (Fact.out : p₀.Prime).ne_zero).toMulEquiv.toMonoidHom))))) →
        ∀ (θ : ℂ →+* PadicAlgCl p₀)
          (sq : SqrtPrime (rationalPrimePlace p₀) (AlgebraicClosure K)) (P : Polynomial K),
          IsKottwitzFramePolynomial θ hΦ C.hodgeFunction
            (KottwitzDual.harrisCharts_hodgeFunction_add_conjugate hΦ C) c' πp sq P →
          ∀ (ℓ : Global.FinitePlace ℚ) [derivedInstances(ℓ)]
            [HasDerivedCategory.{wR} (ModuleCat.{0} (HarrisCoefficientIntegers K ℓ))]
            (lam : FinitePlacesAbove K ℓ), ℓ ≠ rationalPrimePlace p₀ →
            heckeTraceAt(s, c, vθ, a, P)

/-- **The family of all charts.** For the family of all unramified charts
(`KottwitzLocal.ChartFamily.all`), `RightFrame.CMHarrisKottwitzHeckeTraceOnStatement` is
`RightFrame.CMHarrisKottwitzHeckeTraceStatement`: the added hypothesis is `True`. -/
theorem cmHarrisKottwitzHeckeTraceOn_all_iff :
    CMHarrisKottwitzHeckeTraceOnStatement.{wS, wR} D C preservation composition unitCoherence
        associativity comparison symmetry stability square universality dualityNaturality
        polarizationStability compatibility h htor q ρ existence geometry hRigid U
        (KottwitzLocal.ChartFamily.all D.toSecondKindInvolution n) ↔
      CMHarrisKottwitzHeckeTraceStatement.{wS, wR} D C preservation composition unitCoherence
        associativity comparison symmetry stability square universality dualityNaturality
        polarizationStability compatibility h htor q ρ existence geometry hRigid U := by
  constructor
  · intro hOn hdiv hn hρ V _ _ πf hadm hirr hfix s c S₁ hiso
    obtain ⟨a, S, haux, hchart⟩ := hOn hdiv hn hρ πf hadm hirr hfix s c S₁ hiso
    exact ⟨a, S, haux, fun p₀ _ hp hunr c' => hchart p₀ hp hunr c' trivial⟩
  · intro htr hdiv hn hρ V _ _ πf hadm hirr hfix s c S₁ hiso
    obtain ⟨a, S, haux, hchart⟩ := htr hdiv hn hρ πf hadm hirr hfix s c S₁ hiso
    exact ⟨a, S, haux, fun p₀ _ hp hunr c' _ => hchart p₀ hp hunr c'⟩

/-! ## The reduction -/

set_option maxHeartbeats 4000000 in
/-- **Reduction of Kottwitz's (5.1)–(5.5) on a family of charts.** The semisimple Hecke model
(finiteness of `N^i_λ`), the Hecke–Frobenius identity with the matching supplied, the spectral
isolation, the existence of Kottwitz's test functions `f_j`, Kottwitz's local trace identity for
every `f_j`, the existence of right-frame Kottwitz polynomials over the field of definition, the
stable orbital matching on the family `𝒢` (`KottwitzLocal.StableOrbitalMatchingOn`) and
`KottwitzLocal.ChartFamily.IsInfinite 𝒢` give
`RightFrame.CMHarrisKottwitzHeckeTraceOnStatement 𝒢`.

The set `S` is the union of the exceptional sets `S_f` and `S_b` of the two global identities.
At a chart prime `p₀ ∉ S` with a chart of `𝒢`, for every `k > 0`,
`n · ∑ (-1)^i tr(h ∘ Φ_v^k) = ∑ (-1)^i tr(h ∘ f_k) = n · a · tr(f_k | π_{p₀}^{L_p})`; the factor
`n > 0` cancels in `K_λ`, and `tr(f_k | π_{p₀}^{L_p}) = ∑ z^k`. For the auxiliary place,
`KottwitzLocal.ChartFamily.IsInfinite` gives a prime `p₀` at which `𝒢` contains every chart and
which avoids the finite sets `S_f`, `S_b` and the finite exceptional set `S₂` of
`KottwitzUnramified.exists_goodPrimes_factorization`, as well as the primes of `T` and `ℓ`. So
`p₀` lies in the cofinite good-prime set, where the factorization supplies a chart whose level
splits `K_U`; that chart lies in `𝒢`, so it has the matching, and the frame polynomial of
`π_{p₀}` gives the identity. -/
theorem cmHarrisKottwitzHeckeTraceOn_of_inputs
    (𝒢 : KottwitzLocal.ChartFamily D.toSecondKindInvolution n)
    (hmodel : CMHarrisTowerSemisimpleHeckeModelStatement.{wS, wR} D C preservation composition
      unitCoherence associativity comparison symmetry stability square universality
      dualityNaturality polarizationStability compatibility h htor q ρ existence geometry hRigid
      U)
    (hfrob : CMHarrisKottwitzMatchedHeckeFrobeniusTraceStatement.{wS, wR} D C preservation
      composition unitCoherence associativity comparison symmetry stability square universality
      dualityNaturality polarizationStability compatibility h htor q ρ existence geometry hRigid
      U)
    (hspec : CMHarrisKottwitzSpectralIsolationStatement.{wS, wR} D C preservation composition
      unitCoherence associativity comparison symmetry stability square universality
      dualityNaturality polarizationStability compatibility h htor q ρ existence geometry hRigid
      U)
    (htest : KottwitzLocal.SphericalBaseChangeExistenceStatement.{0, 0, 0, 0}
      D.toSecondKindInvolution n hΦ)
    (hsti : ∀ (p₀ : ℕ) [Fact p₀.Prime]
      (c' : UnramifiedChart D.toSecondKindInvolution (rationalPrimePlace p₀) n)
      (θ : ℂ →+* PadicAlgCl p₀) (j : ℕ)
      (T : KottwitzLocal.TestDatum.{0, 0, 0, 0} c' θ C.hodgeFunction j)
      (B : KottwitzLocal.SphericalBaseChange hΦ T),
      KottwitzLocal.SphericalTraceIdentity.{0, 0, 0, 0, 0, 0, 0} hΦ B
        (KottwitzDual.harrisCharts_hodgeFunction_add_conjugate hΦ C))
    (hframe : KottwitzLocal.FramePolynomialExistenceStatement.{0, 0, 0, 0, 0}
      D.toSecondKindInvolution n hΦ)
    (hmatch : KottwitzLocal.StableOrbitalMatchingOn.{0, 0, 0, 0} hΦ C.hodgeFunction 𝒢)
    (hinf : 𝒢.IsInfinite) :
    CMHarrisKottwitzHeckeTraceOnStatement.{wS, wR} D C preservation composition unitCoherence
      associativity comparison symmetry stability square universality dualityNaturality
      polarizationStability compatibility h htor q ρ existence geometry hRigid U 𝒢 := by
  classical
  intro hdiv hn hρ V _ _ πf hadm hirr hfix s c S₁ hiso
  have hconj := KottwitzDual.harrisCharts_hodgeFunction_add_conjugate hΦ C
  have hn0 : 0 < n := lt_trans Nat.zero_lt_one D.rank_gt_one
  -- The fixed vectors `N^i_λ` are finite-dimensional.
  have hfin : ∀ (ℓ : Global.FinitePlace ℚ) [derivedInstances(ℓ)]
      [HasDerivedCategory.{wR} (ModuleCat.{0} (HarrisCoefficientIntegers K ℓ))]
      (lam : FinitePlacesAbove K ℓ) (i : ℕ),
      Module.Finite (FiniteCompletion K lam.1) (towerFixed(i)) := by
    intro ℓ _ _ lam i
    have hmodel' := hmodel hdiv
    beta_reduce at hmodel'
    obtain ⟨N₀, B, _, _, _, _, hBfin, -, -, hBcmp⟩ := hmodel'
    obtain ⟨e₀, he₀⟩ := hBcmp ℓ lam i
    obtain ⟨eL, -⟩ := heckeModelExtendScalars (k := K) (M := FiniteCompletion K lam.1)
      (tower(i)) KU (B i) e₀ he₀
    have := hBfin i
    exact Module.Finite.equiv eL
  obtain ⟨Sf, hSf⟩ := hfrob hdiv hn hρ s c
  obtain ⟨a, Sb, hSb⟩ := hspec hdiv hn hρ πf hadm hirr hfix s c S₁ hiso
  -- The identity at the chart places with the matching.
  have hchart : ∀ (p₀ : ℕ) [Fact p₀.Prime], p₀ ∉ Sf ∪ Sb →
      KottwitzUnramified.IsUnramifiedAt (rationalPrimePlace p₀) F →
      ∀ (c' : UnramifiedChart D.toSecondKindInvolution (rationalPrimePlace p₀) n)
        (Kaway : Subgroup (D.rationalInvolution.PrimeToPoints p₀))
        (hsplit : (inverseOpposite U.obj).subgroup.map
            (D.rationalInvolution.finiteAdelicPointsSplit p₀
              (Fact.out : p₀.Prime).ne_zero).toMulEquiv.toMonoidHom =
          (c'.level.comap (D.rationalInvolution.dividingLocalMap p₀
            ⟨rationalPrimePlace p₀, natCast_mem_rationalPrimePlace p₀⟩).toMonoidHom).prod
            Kaway)
        (πp : SmoothRep.{0, 0, 0} K
          (LocalPoints D.toSecondKindInvolution (rationalPrimePlace p₀)))
        (πaway : Rep.{0} K (D.rationalInvolution.PrimeToPoints p₀)),
        πf.Equiv (Representation.tprod
          (πp.representation.comp
            (D.rationalInvolution.finiteLocalMap (rationalPrimePlace p₀)).toMonoidHom)
          (πaway.ρ.comp ((MonoidHom.snd _ _).comp
            (D.rationalInvolution.finiteAdelicPointsSplit p₀
              (Fact.out : p₀.Prime).ne_zero).toMulEquiv.toMonoidHom))) →
        ∀ θ : ℂ →+* PadicAlgCl p₀,
          KottwitzLocal.ChartStableOrbitalMatching.{0, 0, 0, 0} hΦ C.hodgeFunction c' θ →
          ∀ (sq : SqrtPrime (rationalPrimePlace p₀) (AlgebraicClosure K)) (P : Polynomial K),
          IsKottwitzFramePolynomial θ hΦ C.hodgeFunction hconj c' πp sq P →
          ∀ (ℓ : Global.FinitePlace ℚ) [derivedInstances(ℓ)]
            [HasDerivedCategory.{wR} (ModuleCat.{0} (HarrisCoefficientIntegers K ℓ))]
            (lam : FinitePlacesAbove K ℓ), ℓ ≠ rationalPrimePlace p₀ →
            heckeTraceAt(s, c, vθ, a, P) := by
    intro p₀ _ hp hunr c' Kaway hsplit πp πaway e θ hmc sq P hP ℓ _ _ lam hℓ
    have hadmp : πp.IsAdmissible := isAdmissible_localComponent D U πf hadm hfix hsplit πp
      πaway e
    refine ⟨fun i => hfin ℓ lam i.val, ?_⟩
    let j0 : FiniteCompletion K lam.1 →+* ℂ :=
      (padicAlgClComplexEquiv _).toRingHom.comp (coefficientCompletionEmbedding lam.1)
    refine ⟨j0, 1, fun k hk => ?_⟩
    obtain ⟨T, ⟨B⟩⟩ := htest hn0 p₀ hunr c' θ C.hodgeFunction hconj k hk
    have h1 := hSf p₀ (fun hm => hp (Finset.mem_union_left _ hm)) hunr c' Kaway hsplit θ k hk
      T B (hmc k hk T B) ℓ lam hℓ
    have h2 := hSb p₀ (fun hm => hp (Finset.mem_union_right _ hm)) hunr c' Kaway hsplit πp
      πaway ⟨e⟩ B.fj ℓ lam
    have h3 := (hsti p₀ c' θ k T B hunr hk K πp hadmp sq P hP).2
      (j0.comp (algebraMap K (FiniteCompletion K lam.1)))
    have hnlam : (n : FiniteCompletion K lam.1) ≠ 0 := by
      have : CharZero (FiniteCompletion K lam.1) :=
        charZero_of_injective_algebraMap (algebraMap K (FiniteCompletion K lam.1)).injective
      exact Nat.cast_ne_zero.mpr hn0.ne'
    have h12 := mul_left_cancel₀ hnlam (h1.trans h2)
    rw [← h3, RingHom.comp_apply]
    simpa only [map_sum, map_mul, map_pow, map_neg, map_one, map_intCast] using
      congrArg j0 h12
  -- The auxiliary place: a prime at which `𝒢` contains every chart, outside the exceptional sets.
  have hG1 := KottwitzUnramified.kottwitzGoodPrimesCofinite D
  have hG2 := KottwitzUnramified.unramifiedChartHeckeCommutative.{0, 0, 0, 0}
    D.toSecondKindInvolution n
  obtain ⟨S₂, hS₂⟩ := KottwitzUnramified.exists_goodPrimes_factorization D hG1 hG2
    (inverseOpposite U.obj) (AlgebraicClosure K) πf hadm hirr
  refine ⟨a, Sf ∪ Sb, fun ℓ _ _ lam T => ?_,
    fun p₀ _ hp hunr c' hc' hlevel πp hπp θ sq P hP ℓ _ _ lam hℓ => ?_⟩
  · let f : Global.FinitePlace ℚ → ℕ :=
      fun w => ((Rat.HeightOneSpectrum.primesEquiv w : Nat.Primes) : ℕ)
    let X : Finset ℕ := Sf ∪ Sb ∪ S₂ ∪ (insert ℓ T).image f
    obtain ⟨p₀, _, hpX, h𝒢⟩ := hinf X
    have hpS : p₀ ∉ Sf ∪ Sb := fun hm => hpX (Finset.mem_union_left _
      (Finset.mem_union_left _ hm))
    have hpT : ∀ w ∈ insert ℓ T, w ≠ rationalPrimePlace p₀ := by
      rintro w hw rfl
      exact hpX (Finset.mem_union_right _
        (Finset.mem_image.mpr ⟨_, hw, primesEquiv_rationalPrimePlace p₀⟩))
    obtain ⟨hunr, c', ⟨Kaway, hsplit⟩, πp, πaway, ⟨e⟩⟩ :=
      hS₂ p₀ (fun hm => hpX (Finset.mem_union_left _ (Finset.mem_union_right _ hm)))
    let θ : ℂ →+* PadicAlgCl p₀ := (padicAlgClComplexEquiv p₀).symm.toRingHom
    have hmc := hmatch p₀ c' (h𝒢 c') θ
    obtain ⟨z, hz⟩ := IsAlgClosed.exists_pow_nat_eq
      ((KottwitzUnramified.residuePrime (rationalPrimePlace p₀) : ℕ) :
        AlgebraicClosure K) two_pos
    have hz0 : z ≠ 0 := by
      rintro rfl
      rw [zero_pow two_ne_zero, eq_comm, Nat.cast_eq_zero] at hz
      exact KottwitzUnramified.residuePrime_ne_zero hz
    let sq : SqrtPrime (rationalPrimePlace p₀) (AlgebraicClosure K) :=
      ⟨Units.mk0 z hz0, hz⟩
    have hadmp : πp.IsAdmissible := isAdmissible_localComponent D U πf hadm hfix hsplit πp
      πaway e
    have hsph := isSphericalIrreducible_of_fixedVectors_ne_bot D U πf hirr hfix p₀ hunr c'
      ⟨Kaway, hsplit⟩ πp ⟨πaway, ⟨e⟩⟩
    obtain ⟨P, hP⟩ := hframe hn0 p₀ c' θ C.hodgeFunction hconj K πp hadmp hsph sq
    have hdeg : 0 < P.natDegree := by
      rw [hP.monic_and_natDegree.2, KottwitzDual.kottwitzDim]
      refine Finset.prod_pos fun τ _ => Nat.choose_pos ?_
      have := KottwitzDual.cmHodge_add hΦ C.hodgeFunction hconj τ
      simp only [KottwitzDual.hodgeDegrees]
      omega
    exact ⟨rationalPrimePlace p₀, harrisPlace p₀ θ (Φ C.distinguished),
      fun hm => hpT _ (Finset.mem_insert_of_mem hm) rfl,
      hpT ℓ (Finset.mem_insert_self ℓ T), P, hP.monic_and_natDegree.1, hdeg,
      hP.eval_zero_ne_zero,
      hchart p₀ hpS hunr c' Kaway hsplit πp πaway e θ hmc sq P hP ℓ lam
        (hpT ℓ (Finset.mem_insert_self ℓ T))⟩
  · obtain ⟨Kaway, hsplit⟩ := hlevel
    obtain ⟨πaway, ⟨e⟩⟩ := hπp
    exact hchart p₀ hp hunr c' Kaway hsplit πp πaway e θ (hmatch p₀ c' hc' θ) sq P hP ℓ lam
      hℓ

/-- **The published target from the matching at every chart.** The inputs of
`RightFrame.cmHarrisKottwitzHeckeTraceOn_of_inputs` and the stable orbital matching at every
unramified chart (`KottwitzLocal.StableOrbitalMatchingOn` for `KottwitzLocal.ChartFamily.all`)
give `RightFrame.CMHarrisKottwitzHeckeTraceStatement`: the family of all charts is infinite
(`KottwitzLocal.ChartFamily.isInfinite_all`), and on it the statement on a family is the
published one (`RightFrame.cmHarrisKottwitzHeckeTraceOn_all_iff`). -/
theorem cmHarrisKottwitzHeckeTrace_of_matchedInputs
    (hmodel : CMHarrisTowerSemisimpleHeckeModelStatement.{wS, wR} D C preservation composition
      unitCoherence associativity comparison symmetry stability square universality
      dualityNaturality polarizationStability compatibility h htor q ρ existence geometry hRigid
      U)
    (hfrob : CMHarrisKottwitzMatchedHeckeFrobeniusTraceStatement.{wS, wR} D C preservation
      composition unitCoherence associativity comparison symmetry stability square universality
      dualityNaturality polarizationStability compatibility h htor q ρ existence geometry hRigid
      U)
    (hspec : CMHarrisKottwitzSpectralIsolationStatement.{wS, wR} D C preservation composition
      unitCoherence associativity comparison symmetry stability square universality
      dualityNaturality polarizationStability compatibility h htor q ρ existence geometry hRigid
      U)
    (htest : KottwitzLocal.SphericalBaseChangeExistenceStatement.{0, 0, 0, 0}
      D.toSecondKindInvolution n hΦ)
    (hsti : ∀ (p₀ : ℕ) [Fact p₀.Prime]
      (c' : UnramifiedChart D.toSecondKindInvolution (rationalPrimePlace p₀) n)
      (θ : ℂ →+* PadicAlgCl p₀) (j : ℕ)
      (T : KottwitzLocal.TestDatum.{0, 0, 0, 0} c' θ C.hodgeFunction j)
      (B : KottwitzLocal.SphericalBaseChange hΦ T),
      KottwitzLocal.SphericalTraceIdentity.{0, 0, 0, 0, 0, 0, 0} hΦ B
        (KottwitzDual.harrisCharts_hodgeFunction_add_conjugate hΦ C))
    (hframe : KottwitzLocal.FramePolynomialExistenceStatement.{0, 0, 0, 0, 0}
      D.toSecondKindInvolution n hΦ)
    (hmatch : KottwitzLocal.StableOrbitalMatchingOn.{0, 0, 0, 0} hΦ C.hodgeFunction
      (KottwitzLocal.ChartFamily.all D.toSecondKindInvolution n)) :
    CMHarrisKottwitzHeckeTraceStatement.{wS, wR} D C preservation composition unitCoherence
      associativity comparison symmetry stability square universality dualityNaturality
      polarizationStability compatibility h htor q ρ existence geometry hRigid U :=
  (cmHarrisKottwitzHeckeTraceOn_all_iff D C preservation composition unitCoherence associativity
    comparison symmetry stability square universality dualityNaturality polarizationStability
    compatibility h htor q ρ existence geometry hRigid U).1
    (cmHarrisKottwitzHeckeTraceOn_of_inputs D C preservation composition unitCoherence
      associativity comparison symmetry stability square universality dualityNaturality
      polarizationStability compatibility h htor q ρ existence geometry hRigid U _ hmodel hfrob
      hspec htest hsti hframe hmatch KottwitzLocal.ChartFamily.isInfinite_all)

end Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel.RightFrame
