import Langlands.Shimura.PEL.RightFrame.HarrisTaylorCMKottwitzCohomologyTrace
import Langlands.Shimura.PEL.RightFrame.HarrisTaylorCMKottwitzTraceSides
import Langlands.Shimura.Coefficients.RegularHighestWeight
import Langlands.Shimura.PEL.RightFrame.HarrisTaylorCMKottwitzRegularSupport

/-! # Level purity and regular Hecke isolation on the Harris CM tower

The level purity statement gives weight `i + w` for geometric Frobenius on degree `i`
of the λ-adic cohomology at a small level. The automorphic statement uses a Hecke
element at a smaller level whose positive powers have regular support at a single
auxiliary place and give the same spherical trace identity.

See `HarrisTaylorCMKottwitzRegularIsolation.md` for sources and conventions.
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

set_option hygiene false in
local notation "automorphicCohomology(" χ ", " i ")" =>
  D.automorphicCharacterCohomologyAction C (D.positiveRealScalarStabilizer C) χ
    (D.positiveRealScalarStabilizer_commute C) (D.positiveRealScalarStabilizer_ad C) ρ i

set_option hygiene false in
/-- The operator of `γ ∈ Gal(F̄/F)` on the vectors `N^i_λ` fixed by the ordinary level of `U`. -/
local notation "levelGaloisOperator(" i ", " γ ")" =>
  (fixedVectorsHeckeMap KU ((towerScalars(i, FiniteCompletion K lam.1)).ρ γ).asHom).restrictScalars
    (FiniteCompletion K lam.1)

/-! ## Purity of the level cohomology -/

set_option linter.unusedVariables false in
/-- **Purity of the Frobenius on the level cohomology** (Kottwitz 1992, §5, printed p. 661;
Deligne, *La conjecture de Weil. II*, Corollaire 3.3.6, printed p. 206). Assume that `A` is a
division algebra, that `ρ` is irreducible over `K̄` and that the scalar similitude `t ∈ K^×`
acts on `W` by `t ^ w`, as in `CMHarrisKottwitzTraceComparisonStatement`. There is a finite
set `S` of primes such that for every prime `p₀ ∉ S` unramified in `F`, every
`θ : ℂ → ℚ̄_{p₀}`, every coefficient place `λ` above `ℓ ≠ p₀`, every field embedding
`ι : K_λ → ℂ` and every degree `i`, every eigenvalue in `ℂ` of the chosen geometric
Frobenius at `v = vθ` on `N^i_λ ⊗_{K_λ, ι} ℂ` is a Weil number of weight `i + w` for
the cardinality of the residue field of `v`. -/
def CMHarrisLambdaLevelFrobeniusPurityStatement : Prop :=
  ∀ (_hdiv : ∀ a : A, a ≠ 0 → IsUnit a)
    (_hρ : Representation.IsIrreducible (LinearEquiv.automorphismGroup.toLinearMapMonoidHom.comp
      (ρ.act (AlgebraicClosure K))))
    (w : ℤ)
    (_hw : ∀ (g : (D.rationalInvolution.baseChange K).similitudes) (t : Kˣ),
      ((g.1.1 : K ⊗[ℚ] A) = algebraMap K (K ⊗[ℚ] A) t) →
        ∀ x : W, ρ.rationalAction g x = ((t : K) ^ w) • x),
  ∃ S : Finset ℕ, ∀ (p₀ : ℕ) [Fact p₀.Prime], p₀ ∉ S →
    KottwitzUnramified.IsUnramifiedAt (rationalPrimePlace p₀) F →
    ∀ (θ : ℂ →+* PadicAlgCl p₀) (ℓ : Global.FinitePlace ℚ) [derivedInstances(ℓ)]
      [HasDerivedCategory.{wR} (ModuleCat.{0} (HarrisCoefficientIntegers K ℓ))]
      (lam : FinitePlacesAbove K ℓ), ℓ ≠ rationalPrimePlace p₀ →
      ∀ (ι : FiniteCompletion K lam.1 →+* ℂ) (i : ℕ),
        letI : _root_.Algebra (FiniteCompletion K lam.1) ℂ := ι.toAlgebra
        ∀ z : ℂ, Module.End.HasEigenvalue
            (LinearMap.baseChange ℂ (levelGaloisOperator(i, frobAt(vθ)))) z →
          IsWeilNumber (Ideal.absNorm (vθ).asIdeal) ((i : ℤ) + w) z

/-! ## Automorphic isolation by an element with regular powers -/

set_option linter.unusedVariables false in
/-- **Automorphic isolation for regular coefficients by a Hecke element whose powers have
regular support.** Assume that `A` is a division algebra, that `3 ≤ n` or there is a second
real place, and that `ρ` is irreducible over `K̄` of regular highest weight. Let `j : K → ℂ`
and let `π_f` be admissible and irreducible over `K̄`, with a nonzero `K_U`-fixed vector and
cohomological automorphic occurrence in degree `n - 1` with coefficients `ρ` through `j`.

There are a prime `q₀`, an unramified chart `cq` at `q₀`, a place `w` of `F` above `q₀`, a
subgroup `L_q` of `G(ℚ_{q₀})` and a small level `U'` with
`K_{U'} = K_U ∩ (L_q × G(𝔸_f^{q₀}))`. There are also an integer `e > 0`, a finite set `S₁`
of primes and a family of complex Hecke elements `h_m = ∑_g c_m(g) [K_{U'} g K_{U'}]`.
Each `h_m` has regular support at `w` and `h_m = h_1 ^ m` for `m ≥ 1`.

For every `m ≥ 1`, every prime `p₀ ∉ S₁` unramified in `F`, every chart `c'` at `p₀` with
`K_{U'} = L_p × K^{p₀}`, every factorization `π_f ≅ π_{p₀} ⊗ π^{p₀}` and every rational-valued
`f ∈ H(G(ℚ_{p₀}), L_p)`, the alternating trace of `h_m ∘ f` on the `K_{U'}`-fixed
automorphic cohomology is `(-1)^{n-1} · e · j(tr(f | π_{p₀}^{L_p}))`.

This is a regular-support form of Kottwitz's isolation argument (§1, printed pp. 655–656, and
Lemma 4.2, printed pp. 660–661). For regular `ρ`, middle-degree concentration (Kottwitz,
printed p. 658, and Vogan–Zuckerman, Theorems 5.5–5.6, printed pp. 74–75) and Matsushima's
formula (`cmHarrisAutomorphicMatsushimaHecke`) give a finite-dimensional module `M` in degree
`n - 1`, with summands `π'_f^{K_{U'}}` and their multiplicities.

At a split auxiliary prime with hyperspecial level and spherical `π_f`, take the level-one
principal congruence subgroup `I` in the `GL_n(F_w)` factor. The strictly contracting
diagonals `ϖ^ν` give double cosets `I ϖ^ν I` whose eigenvalue valuations are distinct.
The Iwahori factorization (`diagonalIwahoriContraction`) makes their span closed under
convolution, and the normalized operators multiply by
`compressionMap_mul_of_factor` (Casselman, §§3.3 and 4.1, printed pp. 35–36 and 38–40).
Tensoring that span with the Hecke algebra of the other factors gives a subalgebra `𝓡`
with regular support at `w`. By `SphericalCompressionNonNilpotentStatement`, the local
compression on the spherical constituent has a nonzero eigencharacter on `I`-fixed vectors.

Use the density argument on the simple constituents of `M` over `𝓡`. A constituent with
nonzero `𝓡` action is a tensor of a character of the local span with the fixed-vector
Hecke module of the other factors. Choose one such constituent `S₀` from `π_f`. The element
`h_1` acts on `S₀` by a rank-one projector and kills the other isomorphism classes.
For each positive power the trace counts the occurrences of `S₀`, with the multiplicities
in Matsushima's formula. Outside a common finite set of primes, `f` acts on these occurrences
by the spherical trace of the shared local component. -/
def CMHarrisRegularSupportAutomorphicIsolationStatement : Prop :=
  ∀ (_hdiv : ∀ a : A, a ≠ 0 → IsUnit a)
    (_hn : 3 ≤ n ∨ ∃ τ, τ ≠ C.distinguished)
    (_hρ : Representation.IsIrreducible (LinearEquiv.automorphismGroup.toLinearMapMonoidHom.comp
      (ρ.act (AlgebraicClosure K))))
    (_hreg : Langlands.Shimura.AlgebraInvolution.IsRegularHighestWeight n ρ)
    (j : K →+* ℂ)
    {V : Type} [AddCommGroup V] [Module K V]
    (πf : Representation K D.rationalInvolution.FiniteAdelicPoints V)
    (_hadm : Langlands.IsAdmissible πf)
    (_hirr : Representation.IsIrreducible
      ((Module.End.baseChangeHom K (AlgebraicClosure K) V).toMonoidHom.comp πf))
    (_hfix : ∃ v : V, v ≠ 0 ∧ ∀ g ∈ (inverseOpposite U.obj).subgroup, πf g v = v)
    (_hcoh : D.IsCohomologicalAutomorphicFinitePart C j πf ρ (n - 1)),
    letI : _root_.Algebra K ℂ := j.toAlgebra
    ∃ (q₀ : ℕ) (_ : Fact q₀.Prime)
      (cq : UnramifiedChart D.toSecondKindInvolution (rationalPrimePlace q₀) n)
      (w : FinitePlacesAbove F (rationalPrimePlace q₀))
      (Lq : Subgroup (LocalPoints D.toSecondKindInvolution (rationalPrimePlace q₀)))
      (U' : SmallCMLevel D) (e : ℕ)
      (s : ℕ → Finset D.rationalInvolution.FiniteAdelicPoints)
      (c : ℕ → D.rationalInvolution.FiniteAdelicPoints → ℂ) (S₁ : Finset ℕ),
      (inverseOpposite U'.obj).subgroup = (inverseOpposite U.obj).subgroup ⊓
          Lq.comap (D.rationalInvolution.finiteLocalMap (rationalPrimePlace q₀)).toMonoidHom ∧
      0 < e ∧
      (∀ m : ℕ, HasRegularSupportAt D U' q₀ cq w (s m) (c m)) ∧
      (∀ m : ℕ, 0 < m →
        levelHeckeCombination (inverseOpposite U'.obj) ℂ (s m) (c m) =
          levelHeckeCombination (inverseOpposite U'.obj) ℂ (s 1) (c 1) ^ m) ∧
      ∀ m : ℕ, 0 < m → ∀ (p₀ : ℕ) [Fact p₀.Prime], p₀ ∉ S₁ →
        KottwitzUnramified.IsUnramifiedAt (rationalPrimePlace p₀) F →
        ∀ (c' : UnramifiedChart D.toSecondKindInvolution (rationalPrimePlace p₀) n)
          (Kaway : Subgroup (D.rationalInvolution.PrimeToPoints p₀))
          (hsplit : (inverseOpposite U'.obj).subgroup.map
              (D.rationalInvolution.finiteAdelicPointsSplit p₀
                (Fact.out : p₀.Prime).ne_zero).toMulEquiv.toMonoidHom =
            (c'.level.comap (D.rationalInvolution.dividingLocalMap p₀
              ⟨rationalPrimePlace p₀, natCast_mem_rationalPrimePlace p₀⟩).toMonoidHom).prod
              Kaway)
          (πp : SmoothRep.{0, 0, 0} K
            (LocalPoints D.toSecondKindInvolution (rationalPrimePlace p₀)))
          (πaway : Rep.{0} K (D.rationalInvolution.PrimeToPoints p₀)),
          Nonempty (πf.Equiv (Representation.tprod
            (πp.representation.comp
              (D.rationalInvolution.finiteLocalMap (rationalPrimePlace p₀)).toMonoidHom)
            (πaway.ρ.comp ((MonoidHom.snd _ _).comp
              (D.rationalInvolution.finiteAdelicPointsSplit p₀
                (Fact.out : p₀.Prime).ne_zero).toMulEquiv.toMonoidHom)))) →
          ∀ f : LevelHeckeAlgebra ℚ c'.level,
            (∑ i : Fin (2 * (n - 1) + 1), (-1 : ℂ) ^ i.val *
              LinearMap.trace ℂ _ (quotientDirectSumHeckeLocalOperator hsplit (s m) (c m) f
                fun χ₀ : KottwitzReal.positiveRealScalars →* ℂˣ =>
                  automorphicCohomology(χ₀, i.val))) =
              (-1 : ℂ) ^ (n - 1) * (e : ℂ) *
                j (KottwitzLocal.sphericalHeckeTrace πp.representation f)
end Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel.RightFrame
