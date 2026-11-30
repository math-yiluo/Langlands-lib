import Langlands.Shimura.PEL.HarrisTaylorCMKottwitzRegularStatement
import Langlands.Cohomology.Weights.PowerTraces

/-! # Kottwitz's trace identity without purity from three named inputs

Three statements on the Harris CM tower at a fixed small level `U`, each the input of one
part of Kottwitz (1992), §5: the unramifiedness of the cohomology at the places of good
reduction, uniformly in the coefficient prime (first paragraph of §5, printed p. 661); the
vanishing of the cohomology above twice the dimension; and the Frobenius power-trace
identity (5.5) on the Hecke multiplicity spaces, with the spherical support of §6. The
theorem `cmHarrisKottwitzTraceIdentity_of_inputs` derives the published
`CMHarrisKottwitzTraceIdentityStatement` from them, passing from power traces to
characteristic rational functions as in (5.6). See `HarrisTaylorCMKottwitzTraceIdentityInputs.md`.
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
open Langlands.Shimura.IsotypicGaloisAction
open Langlands.Shimura.ContinuousIsotypicGaloisRepresentation
open Langlands.GaloisRepresentation (chosenClosureEmbedding)
open Langlands.Shimura.DecompositionGroupAction (geometricFrobenius)
open Langlands.Shimura.KottwitzUnramified (UnramifiedChart LocalPoints SqrtPrime)
open Langlands.Shimura.KottwitzDual (IsKottwitzPolynomial)
open Langlands.Cohomology.Weights
open Langlands.AlgebraicGeometry

/-! ## Algebraic lemmas -/

/-- Kottwitz §5, passage from (5.5) to (5.6), on finite-dimensional models: if the signed
power traces of automorphisms `T i` agree eventually with `a` times the power sums of the
roots of a monic `P` with nonzero constant term, then the complex characteristic polynomials
of the `T i` satisfy the alternating identity with `P`. -/
private theorem charpoly_traceIdentity_of_powerTrace
    {K R : Type} [Field K] [NumberField K] [Field R]
    (d : ℕ) (a : ℤ) (j : R →+* ℂ) (f : K →+* R)
    (P : Polynomial K) (hPm : P.Monic) (hP0 : P.eval 0 ≠ 0)
    (M : Fin (2 * d + 1) → ModuleCat.{0} R)
    (hfin : ∀ i, Module.Finite R (M i))
    (T : ∀ i, (M i) ≃ₗ[R] (M i))
    (htrace : ∃ N : ℕ, ∀ k ≥ N,
      ∑ i, (-1 : ℂ) ^ i.val * complexPowerTrace j (T i).toLinearMap k =
        (a : ℂ) * rootPowerSum (P.map (j.comp f)) k) :
    CMHarrisKottwitzTraceIdentity d a (j.comp f) P
      (fun i => letI := hfin i; (T i).toLinearMap.charpoly.map j) := by
  let H : Fin (2 * d + 1) → ℂ[X] :=
    fun i => letI := hfin i; (T i).toLinearMap.charpoly.map j
  have hm (i) : (H i).Monic := by
    let := hfin i
    exact (LinearMap.charpoly_monic _).map _
  have hu (i) : IsUnit (T i).toLinearMap :=
    ⟨LinearEquiv.automorphismGroup.toLinearMapMonoidHom.toHomUnits (T i), rfl⟩
  have hz (i) : (H i).eval 0 ≠ 0 := by
    let := hfin i
    change ((T i).toLinearMap.charpoly.map j).eval 0 ≠ 0
    have he : ((T i).toLinearMap.charpoly.map j).eval 0 =
        j ((T i).toLinearMap.charpoly.eval 0) := by
      simpa only [map_zero] using Polynomial.eval_map_apply (f := j)
        (p := (T i).toLinearMap.charpoly) 0
    rw [he]
    exact (_root_.map_ne_zero j).2 (charpoly_eval_zero_ne_zero_of_isUnit _ (hu i))
  have hpz : (P.map (j.comp f)).eval 0 ≠ 0 := by
    have he : (P.map (j.comp f)).eval 0 = (j.comp f) (P.eval 0) := by
      simpa only [map_zero] using Polynomial.eval_map_apply (f := j.comp f) (p := P) 0
    rw [he]
    exact (_root_.map_ne_zero _).2 hP0
  obtain ⟨N, hN⟩ := htrace
  refine ⟨hm, ?_⟩
  apply alternatingPolynomial_eq_zpow_of_eventual_powerSums hm hz (hPm.map _) hpz
    (N := N)
  intro k hk
  rw [← hN k hk]
  refine Finset.sum_congr rfl fun i _ => congrArg (fun z => (-1 : ℂ) ^ i.val * z) ?_
  let := hfin i
  exact (complexPowerTrace_eq_rootPowerSum j (T i).toLinearMap (hu i) k).symm

/-- A matrix unit over a field has characteristic polynomial with nonzero constant term. -/
private theorem matrix_charpoly_eval_zero_ne_zero' {ι R : Type*} [Fintype ι] [DecidableEq ι]
    [Field R] (M : Matrix ι ι R) (hM : IsUnit M) : M.charpoly.eval 0 ≠ 0 := by
  rw [Matrix.eval_charpoly, map_zero, zero_sub, Matrix.det_neg]
  exact mul_ne_zero (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero))
    (hM.map Matrix.detMonoidHom).ne_zero

/-- The matrix of a linear automorphism in a basis is a unit. -/
private theorem isUnit_toMatrix_linearEquiv' {ι R M : Type*} [Fintype ι] [DecidableEq ι]
    [CommSemiring R] [AddCommMonoid M] [Module R M] (b : Module.Basis ι R M) (e : M ≃ₗ[R] M) :
    IsUnit (LinearMap.toMatrix b b e.toLinearMap) := by
  have he : IsUnit (e.toLinearMap : Module.End R M) :=
    ⟨LinearEquiv.automorphismGroup.toLinearMapMonoidHom.toHomUnits e, rfl⟩
  exact he.map (LinearMap.toMatrixAlgEquiv b)

open scoped Classical in
/-- Kottwitz's polynomial is the characteristic polynomial of an automorphism, so its constant
term is nonzero. -/
private theorem kottwitzCharpoly_eval_zero_ne_zero' {S : Type*} [Fintype S] {n : ℕ}
    {L : Type*} [Field L] (hS : S × Bool → ℕ) (hsum : ∀ τ, hS (τ, true) + hS (τ, false) = n)
    (G : KottwitzDual.CMPerm S) (f : ℕ)
    (hGf : ∀ x, hS (((G ^ f : KottwitzDual.CMPerm S) : Equiv.Perm (S × Bool)) x) = hS x)
    (s : Lˣ) (x : KottwitzDual.DualGroup S n L) :
    (KottwitzDual.kottwitzCharpoly hS hsum G f hGf s x).eval 0 ≠ 0 := by
  unfold KottwitzDual.kottwitzCharpoly
  refine matrix_charpoly_eval_zero_ne_zero' _ ?_
  unfold KottwitzDual.kottwitzFrobenius
  exact isUnit_toMatrix_linearEquiv' _ _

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
/-- `π_f ⊗_K K_λ`. -/
local notation "τλ" =>
  (Module.End.baseChangeHom K (FiniteCompletion K lam.1) V).toMonoidHom.comp πf

set_option hygiene false in
/-- The place `v` of `F` determined by `θ`, via `Φ τ₁ : F → ℂ`. -/
local notation "vθ" => (harrisPlace p₀ θ (Φ C.distinguished)).1

set_option hygiene false in
local notation "fixedComparison(" i ")" => CMHarrisLambdaTowerFixedVectorComparison D C preservation
  composition unitCoherence associativity comparison symmetry stability square universality
  dualityNaturality polarizationStability compatibility h htor q ℓ ρ existence geometry
  hRigid lam i

set_option hygiene false in
local notation "heckeMultiplicity(" i ")" => cmHarrisLambdaTowerHeckeMultiplicity D C preservation
  composition unitCoherence associativity comparison symmetry stability square universality
  dualityNaturality polarizationStability compatibility h htor q ℓ ρ existence geometry
  hRigid lam i (FiniteCompletion K lam.1) (τλ) U

set_option hygiene false in
local notation "levelCohomology(" i ")" => cmHarrisLambdaCohomology D C preservation composition
  unitCoherence associativity comparison symmetry stability square universality
  dualityNaturality polarizationStability compatibility h htor q U ρ ℓ existence geometry
  (hRigid U) lam i

set_option hygiene false in
local notation "levelUnramified(" v ", " i ")" => CMHarrisLambdaCohomologyUnramifiedAt D C preservation
  composition unitCoherence associativity comparison symmetry stability square universality
  dualityNaturality polarizationStability compatibility h htor q U ρ ℓ existence geometry
  (hRigid U) lam i v

set_option hygiene false in
local notation "frobeniusComparison(" v ", " H ")" =>
  CMHarrisKottwitzFrobeniusComparison D C preservation composition unitCoherence associativity
    comparison symmetry stability square universality dualityNaturality polarizationStability
    compatibility h htor q ρ existence geometry hRigid U ℓ lam πf v H

set_option hygiene false in
local notation "traceIdentity(" j ", " P ", " H ")" =>
  CMHarrisKottwitzTraceIdentity (n - 1) a
    (j.comp (algebraMap K (FiniteCompletion K lam.1))) P (fun i => (H i).map j)

/-! ## The geometric inputs -/

set_option linter.unusedVariables false in
/-- **Good reduction**, uniformly in the coefficient prime (Kottwitz 1992, §5, first
paragraph, printed p. 661): there is a finite set `S₀` of finite places of `ℚ` such that at
every place `v` of `F` above a place `p ∉ S₀`, for every coefficient place `λ` above a prime
`ℓ ≠ p` and every degree `i`, the cohomology `H^i(S_U ×_F F̄, W)_λ` is unramified at `v`.
The set does not depend on `λ`. The source states this, together with the weight, for the
smooth projective model of `S_U` and the smooth extension of the coefficient sheaf at the
good places; unramifiedness alone follows from the model by smooth and proper base change
(Milne, *Étale cohomology*, VI, Cor. 4.2). -/
def CMHarrisKottwitzGoodReductionUnramifiedStatement : Prop :=
  ∀ (_hdiv : ∀ a : A, a ≠ 0 → IsUnit a)
    (_hn : 3 ≤ n ∨ ∃ τ, τ ≠ C.distinguished),
  ∃ S₀ : Finset (Global.FinitePlace ℚ), ∀ p : Global.FinitePlace ℚ, p ∉ S₀ →
    ∀ (v : FinitePlacesAbove F p) (ℓ : Global.FinitePlace ℚ) [derivedInstances(ℓ)]
      [HasDerivedCategory.{wR} (ModuleCat.{0} (HarrisCoefficientIntegers K ℓ))]
      (lam : FinitePlacesAbove K ℓ), ℓ ≠ p → ∀ i : ℕ, levelUnramified(v.1, i)

set_option linter.unusedVariables false in
/-- **Range of degrees**: the cohomology `H^i(S_U ×_F F̄, W)_λ` vanishes in every degree
`i > 2(n - 1)`, twice the dimension of `S_U`, for every coefficient place `λ`. For the
torsion stages this is the bound on the cohomological dimension of a variety over a
separably closed field (SGA 4, Exp. X, Cor. 4.3; Milne, *Étale cohomology*, VI, Thm. 1.1);
Kottwitz 1992 uses the range `0 ≤ i ≤ 2 dim S_K` in §5 and in (6.1), printed p. 664. -/
def CMHarrisKottwitzCohomologyDegreeBoundStatement : Prop :=
  ∀ (_hdiv : ∀ a : A, a ≠ 0 → IsUnit a)
    (_hn : 3 ≤ n ∨ ∃ τ, τ ≠ C.distinguished)
    (ℓ : Global.FinitePlace ℚ) [derivedInstances(ℓ)]
    [HasDerivedCategory.{wR} (ModuleCat.{0} (HarrisCoefficientIntegers K ℓ))]
    (lam : FinitePlacesAbove K ℓ) (i : ℕ), 2 * (n - 1) < i →
    Subsingleton (levelCohomology(i)).V

/-! ## Power traces at a place -/

section AtPlace

variable (ℓ : Global.FinitePlace ℚ) [derivedInstances(ℓ)]
  [HasDerivedCategory.{wR} (ModuleCat.{0} (HarrisCoefficientIntegers K ℓ))]
  (lam : FinitePlacesAbove K ℓ) {V : Type} [AddCommGroup V] [Module K V]
  (πf : Representation K D.rationalInvolution.FiniteAdelicPoints V)

local notation "Rλ" => FiniteCompletion K lam.1
local notation "degrees" => Fin (2 * (n - 1) + 1)

set_option hygiene false in
local notation "FrobOnMultiplicity(" v ", " i ")" =>
  (geometricFrobenius (ModuleCat.{0} Rλ) v (heckeMultiplicity(i))
    (chosenClosureEmbedding (NumberField.FinitePlace.embedding (K := F) v))).hom

set_option linter.unusedVariables false in
/-- Kottwitz's (5.5) at the place `v` of `F`, without weights: finite-dimensional spaces
`M i` (`i ≤ 2(n - 1)`) over `K_λ` with automorphisms `T i`, an embedding `j : K_λ → ℂ`, such
that for all large `m` the alternating sum over `i` of the traces of `T i ^ m` is `a` times
the sum of the `m`-th powers of the roots of `P`; and, under the fixed-vector comparison in
degree `i`, an isomorphism of `M i` with the Hecke multiplicity space `W^i(π_f)_λ` carrying
`T i` to the chosen geometric Frobenius at `v`. -/
def CMHarrisKottwitzAtPlaceTrace (v : Global.FinitePlace F) (a : ℤ) (P : Polynomial K) :
    Prop :=
  ∃ (j : Rλ →+* ℂ) (M : degrees → ModuleCat.{0} Rλ)
    (hfin : ∀ i, Module.Finite Rλ (M i)) (T : ∀ i, (M i) ≃ₗ[Rλ] (M i)),
    (∃ N : ℕ, ∀ k ≥ N,
      ∑ i, (-1 : ℂ) ^ i.val * complexPowerTrace j (T i).toLinearMap k =
        (a : ℂ) * rootPowerSum (P.map (j.comp (algebraMap K Rλ))) k) ∧
    ∀ i : degrees, fixedComparison(i.val) →
      ∃ e : (M i) ≃ₗ[Rλ] (heckeMultiplicity(i.val)).V,
        (e : (M i) →ₗ[Rλ] (heckeMultiplicity(i.val)).V) ∘ₗ (T i).toLinearMap =
          FrobOnMultiplicity(v, i.val) ∘ₗ (e : (M i) →ₗ[Rλ] (heckeMultiplicity(i.val)).V)

set_option hygiene false in
local notation "traceAt(" v ", " a' ", " P ")" =>
  CMHarrisKottwitzAtPlaceTrace D C preservation composition unitCoherence associativity
    comparison symmetry stability square universality dualityNaturality polarizationStability
    compatibility h htor q ρ existence geometry hRigid U ℓ lam πf v a' P

set_option maxHeartbeats 1800000 in
/-- At a place where the cohomology is unramified in every degree, the power traces give
the Frobenius comparison and the alternating identity with `P`. -/
theorem cmHarrisKottwitz_traceIdentity_atPlace (v : Global.FinitePlace F) (a : ℤ)
    (P : Polynomial K) (hPm : P.Monic) (hP0 : P.eval 0 ≠ 0)
    (hunr : ∀ i : degrees, levelUnramified(v, i.val)) (htrace : traceAt(v, a, P)) :
    ∃ (j : Rλ →+* ℂ) (H : degrees → Polynomial Rλ),
      frobeniusComparison(v, H) ∧ traceIdentity(j, P, H) := by
  obtain ⟨j, M, hfin, T, hpow, hcomp⟩ := htrace
  let H : degrees → Polynomial Rλ := fun i => letI := hfin i; (T i).toLinearMap.charpoly
  refine ⟨j, H, ?_, ?_⟩
  · intro i
    refine ⟨hunr i, fun hfix => ?_⟩
    obtain ⟨e, he⟩ := hcomp i hfix
    let := hfin i
    let hfin' := Module.Finite.of_surjective e.toLinearMap e.surjective
    let := hfin'
    exact ⟨hfin', (FrobeniusPolynomial.charpoly_eq_of_comp_eq e he).symm⟩
  · exact charpoly_traceIdentity_of_powerTrace _ a j (algebraMap K Rλ) P hPm hP0
      M hfin T hpow

/-- Under the fixed-vector comparison in degree `i`, the Hecke multiplicity space in degree
`i` vanishes when the cohomology at level `U` in degree `i` does: the vectors of the tower
fixed by the level of `U` are the cohomology at level `U`. -/
theorem subsingleton_cmHarrisHeckeMultiplicity_of_level (i : ℕ) (hfix : fixedComparison(i))
    (hsub : Subsingleton (levelCohomology(i)).V) : Subsingleton (heckeMultiplicity(i)).V := by
  let e := cmHarrisLambdaTowerExtendScalarsFixedVectorsIso D C preservation composition
    unitCoherence associativity comparison symmetry stability square universality
    dualityNaturality polarizationStability compatibility h htor q ℓ ρ existence geometry
    hRigid lam i Rλ hfix U
  have hbase : Subsingleton (LatticeGaloisRepresentation.baseChangeAction (L := Rλ)
      (levelCohomology(i))).V :=
    inferInstanceAs (Subsingleton (Rλ ⊗[Rλ] (levelCohomology(i)).V))
  have hfixed : Subsingleton ((Langlands.Shimura.LevelHecke.fixedVectorsActionFunctor Rλ
      (Field.absoluteGaloisGroup F) (inverseOpposite U.obj).subgroup).obj
        (cmHarrisLambdaTowerExtendScalars D C preservation composition unitCoherence
          associativity comparison symmetry stability square universality dualityNaturality
          polarizationStability compatibility h htor q ℓ ρ existence geometry hRigid lam i
          Rλ)).V := by
    refine ⟨fun x y => ?_⟩
    have hinj := (ConcreteCategory.injective_of_mono_of_preservesPullback e.inv.hom)
    exact hinj (Subsingleton.elim _ _)
  refine ⟨fun f g => LinearMap.ext fun x => ?_⟩
  exact Subsingleton.elim (h := hfixed) _ _

end AtPlace

set_option hygiene false in
local notation "traceAt(" v ", " a' ", " P ")" =>
  CMHarrisKottwitzAtPlaceTrace D C preservation composition unitCoherence associativity
    comparison symmetry stability square universality dualityNaturality polarizationStability
    compatibility h htor q ρ existence geometry hRigid U ℓ lam πf v a' P

/-! ## The trace input -/

set_option linter.unusedVariables false in
/-- **Kottwitz (1992), (5.1)–(5.5) and the spherical support of §6**, without weights, on
the Harris CM tower at level `U`. Under the hypotheses of the published
`CMHarrisKottwitzTraceIdentityStatement` there are `a : ℤ` and a finite set `S` of primes
such that:

* for every coefficient place `λ` above `ℓ` and every finite set `T` of finite places of `ℚ`,
  there are a place `p ∉ T` of `ℚ` with `p ≠ ℓ`, a place `v` of `F` above `p` and a monic
  `P` of positive degree with nonzero constant term such that the power-trace identity
  `CMHarrisKottwitzAtPlaceTrace` holds at `v` with `a` and `P`;
* at every prime `p₀ ∉ S` where `F` is unramified, the level is a standard unramified chart
  level and `π_{p₀}` is a component of `π_f`: if `a ≠ 0` then `π_{p₀}` is spherical; for
  every Kottwitz polynomial `P = P(π_{p₀}, F_v)` at `v = vθ` and every coefficient place above
  `ℓ ≠ p₀`, the power-trace identity holds at `vθ` with `a` and `P` ((5.5)); and if `π_{p₀}` is
  not spherical, the power-trace identity holds at `vθ` with `a` and `P = 1` (the traces
  vanish, (5.5)). -/
def CMHarrisKottwitzPowerTraceIdentityStatement : Prop :=
  ∀ (_hdiv : ∀ a : A, a ≠ 0 → IsUnit a)
    (_hn : 3 ≤ n ∨ ∃ τ, τ ≠ C.distinguished)
    (_hρ : Representation.IsIrreducible (LinearEquiv.automorphismGroup.toLinearMapMonoidHom.comp
      (ρ.act (AlgebraicClosure K))))
    {V : Type} [AddCommGroup V] [Module K V]
    (πf : Representation K D.rationalInvolution.FiniteAdelicPoints V)
    (_hadm : Langlands.IsAdmissible πf)
    (_hirr : Representation.IsIrreducible
      ((Module.End.baseChangeHom K (AlgebraicClosure K) V).toMonoidHom.comp πf)),
  ∃ (a : ℤ) (S : Finset ℕ),
    (∀ (ℓ : Global.FinitePlace ℚ) [derivedInstances(ℓ)]
      [HasDerivedCategory.{wR} (ModuleCat.{0} (HarrisCoefficientIntegers K ℓ))]
      (lam : FinitePlacesAbove K ℓ) (T : Finset (Global.FinitePlace ℚ)),
      ∃ (p : Global.FinitePlace ℚ) (v : FinitePlacesAbove F p), p ∉ T ∧ ℓ ≠ p ∧
        ∃ P : Polynomial K, P.Monic ∧ 0 < P.natDegree ∧ P.eval 0 ≠ 0 ∧ traceAt(v.1, a, P)) ∧
    ∀ (p₀ : ℕ) [Fact p₀.Prime], p₀ ∉ S →
      KottwitzUnramified.IsUnramifiedAt (rationalPrimePlace p₀) F →
      ∀ c : UnramifiedChart D.toSecondKindInvolution (rationalPrimePlace p₀) n,
      (∃ Kaway : Subgroup (D.rationalInvolution.PrimeToPoints p₀),
        (inverseOpposite U.obj).subgroup.map
            (D.rationalInvolution.finiteAdelicPointsSplit p₀
              (Fact.out : p₀.Prime).ne_zero).toMulEquiv.toMonoidHom =
          (c.level.comap (D.rationalInvolution.dividingLocalMap p₀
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
        (a ≠ 0 → c.IsSphericalIrreducible (AlgebraicClosure K) πp) ∧
        (∀ (θ : ℂ →+* PadicAlgCl p₀)
          (s : SqrtPrime (rationalPrimePlace p₀) (AlgebraicClosure K)) (P : Polynomial K),
          IsKottwitzPolynomial c θ hΦ C.hodgeFunction
            (KottwitzDual.harrisCharts_hodgeFunction_add_conjugate hΦ C) πp s P →
          ∀ (ℓ : Global.FinitePlace ℚ) [derivedInstances(ℓ)]
            [HasDerivedCategory.{wR} (ModuleCat.{0} (HarrisCoefficientIntegers K ℓ))]
            (lam : FinitePlacesAbove K ℓ), ℓ ≠ rationalPrimePlace p₀ → traceAt(vθ, a, P)) ∧
        (¬ c.IsSphericalIrreducible (AlgebraicClosure K) πp →
          ∀ (θ : ℂ →+* PadicAlgCl p₀) (ℓ : Global.FinitePlace ℚ) [derivedInstances(ℓ)]
            [HasDerivedCategory.{wR} (ModuleCat.{0} (HarrisCoefficientIntegers K ℓ))]
            (lam : FinitePlacesAbove K ℓ), ℓ ≠ rationalPrimePlace p₀ →
            traceAt(vθ, a, (1 : Polynomial K)))

/-! ## The reduction -/

set_option maxHeartbeats 4000000 in
/-- The three inputs give Kottwitz's trace identity without purity,
`CMHarrisKottwitzTraceIdentityStatement`, for both derived-category universes. The integer
`a` is that of the trace input; the exceptional primes are those of the trace input and the
primes below the places of bad reduction. -/
theorem cmHarrisKottwitzTraceIdentity_of_inputs
    (hunr : CMHarrisKottwitzGoodReductionUnramifiedStatement.{wS, wR} D C preservation
      composition unitCoherence associativity comparison symmetry stability square universality
      dualityNaturality polarizationStability compatibility h htor q ρ existence geometry
      hRigid U)
    (hdeg : CMHarrisKottwitzCohomologyDegreeBoundStatement.{wS, wR} D C preservation
      composition unitCoherence associativity comparison symmetry stability square universality
      dualityNaturality polarizationStability compatibility h htor q ρ existence geometry
      hRigid U)
    (htr : CMHarrisKottwitzPowerTraceIdentityStatement.{wS, wR} D C preservation composition
      unitCoherence associativity comparison symmetry stability square universality
      dualityNaturality polarizationStability compatibility h htor q ρ existence geometry
      hRigid U) :
    CMHarrisKottwitzTraceIdentityStatement.{wS, wR} D C preservation composition unitCoherence
      associativity comparison symmetry stability square universality dualityNaturality
      polarizationStability compatibility h htor q ρ existence geometry hRigid U := by
  classical
  intro hdiv hn hρ V _ _ πf hadm hirr
  obtain ⟨S₀, hS₀⟩ := hunr hdiv hn
  obtain ⟨a, S, haux, hchart⟩ := @htr hdiv hn hρ V _ _ πf hadm hirr
  let f : Global.FinitePlace ℚ → ℕ :=
    fun w => ((Rat.HeightOneSpectrum.primesEquiv w : Nat.Primes) : ℕ)
  refine ⟨a, S ∪ S₀.image f, ?_, ?_⟩
  · intro ℓ hS hR lam
    refine ⟨?_, fun i hi hfix => ?_⟩
    · obtain ⟨p, v, hpT, hℓ, P, hPm, hPdeg, hP0, hPv⟩ := @haux ℓ hS hR lam S₀
      obtain ⟨j, H, hFrob, hid⟩ := cmHarrisKottwitz_traceIdentity_atPlace D C preservation
        composition unitCoherence associativity comparison symmetry stability square
        universality dualityNaturality polarizationStability compatibility h htor q ρ
        existence geometry hRigid U ℓ lam πf v.1 a P hPm hP0
        (fun i => @hS₀ p hpT v ℓ hS hR lam hℓ i.val) hPv
      exact ⟨p, v, hℓ, j, H, P, hPm, hPdeg, hFrob, hid⟩
    · exact subsingleton_cmHarrisHeckeMultiplicity_of_level D C preservation composition
        unitCoherence associativity comparison symmetry stability square universality
        dualityNaturality polarizationStability compatibility h htor q ρ existence geometry
        hRigid U ℓ lam πf i hfix (@hdeg hdiv hn ℓ hS hR lam i hi)
  · intro p₀ hp₀ hp hunrF c hlevel πp hπp
    have hpS : p₀ ∉ S := fun hmem => hp (Finset.mem_union_left _ hmem)
    have hp₀S₀ : rationalPrimePlace p₀ ∉ S₀ := fun hmem =>
      hp (Finset.mem_union_right _
        (Finset.mem_image.mpr ⟨_, hmem, primesEquiv_rationalPrimePlace p₀⟩))
    obtain ⟨hsph, hpolys, hnonsph⟩ := @hchart p₀ hp₀ hpS hunrF c hlevel πp hπp
    refine ⟨hsph, ?_, ?_⟩
    · intro θ s P hP ℓ hS hR lam hℓ
      have hPm := hP.monic_and_natDegree.1
      have hP0 : P.eval 0 ≠ 0 := by
        have hnonzero : (P.map (algebraMap K (AlgebraicClosure K))).eval 0 ≠ 0 := by
          obtain ⟨-, t, -, -, heq⟩ := hP
          rw [heq]
          exact kottwitzCharpoly_eval_zero_ne_zero' _ _ _ _ _ _ _
        intro hzero
        exact hnonzero (by
          simpa only [map_zero, hzero] using Polynomial.eval_map_apply
            (f := algebraMap K (AlgebraicClosure K)) (p := P) 0)
      exact cmHarrisKottwitz_traceIdentity_atPlace D C preservation composition unitCoherence
        associativity comparison symmetry stability square universality dualityNaturality
        polarizationStability compatibility h htor q ρ existence geometry hRigid U ℓ lam πf
        vθ a P hPm hP0
        (fun i => @hS₀ (rationalPrimePlace p₀) hp₀S₀ (harrisPlace p₀ θ (Φ C.distinguished))
          ℓ hS hR lam hℓ i.val)
        (@hpolys θ s P hP ℓ hS hR lam hℓ)
    · intro hns θ ℓ hS hR lam hℓ
      exact cmHarrisKottwitz_traceIdentity_atPlace D C preservation composition unitCoherence
        associativity comparison symmetry stability square universality dualityNaturality
        polarizationStability compatibility h htor q ρ existence geometry hRigid U ℓ lam πf
        vθ a 1 Polynomial.monic_one (by simp)
        (fun i => @hS₀ (rationalPrimePlace p₀) hp₀S₀ (harrisPlace p₀ θ (Φ C.distinguished))
          ℓ hS hR lam hℓ i.val)
        (@hnonsph hns θ ℓ hS hR lam hℓ)

end Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel
