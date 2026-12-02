import Langlands.Shimura.PEL.HarrisTaylorCMKottwitzPowerTraceReduction

/-! # Kottwitz's isolating Hecke function on the Harris CM tower

Kottwitz (1992) proves (5.5) for an irreducible admissible `π_f` with nonzero vectors fixed by
his level `K` in two steps. First (§1, printed pp. 655–656, and §5, printed p. 661) he fixes a
Hecke function `f_∞` of level `K` that acts by zero on the irreducible constituents of the
cohomology other than `π_f^K`, has trace one on `π_f^K` and is the unit at `p` for almost all
primes `p`; it is chosen so that `tr(Φ^j; W(π_f)_λ) = tr(f_∞ × Φ^j; H_λ)`. Then (5.1)–(5.5),
printed pp. 661–663, compute `tr(f_∞ × Φ^j; H_λ)`.

This module states the first step on the Harris CM tower at the level `U`, with the Hecke
function a `K`-linear combination of double cosets of the ordinary level of `U`:

* `IsCMHarrisKottwitzIsolatingHeckeDatum`: Kottwitz's conditions on the Hecke function;
* `CMHarrisKottwitzIsolatingHeckeFunctionStatement`: an isolating Hecke function exists and
  projects the Hecke–Galois traces on the fixed vectors of the tower onto the Hecke
  multiplicity spaces, degree by degree.

It defines the Hecke-projected form of the power-trace identity at a place,
`CMHarrisKottwitzHeckeTraceAt`, which asserts the finiteness of the fixed vectors it traces,
and proves that under the projection it gives the power-trace identity
`CMHarrisKottwitzAtPlaceTrace` (`cmHarrisKottwitzAtPlaceTrace_of_heckeTraceAt`). See
`HarrisTaylorCMKottwitzIsolatingHeckeFunction.md`.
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
open Langlands.GaloisRepresentation (chosenClosureEmbedding padicAlgClComplexEquiv
  coefficientCompletionEmbedding geometricFrobeniusLift)
open Langlands.Shimura.DecompositionGroupAction (geometricFrobenius localRestriction)
open Langlands.Shimura.LevelHecke (LevelHeckeAlgebra doubleCoset)
open Langlands.Shimura.HeckeMultiplicityGaloisRepresentation (fixedVectorsHeckeMap)
open Langlands.Cohomology.Weights
open Langlands.AlgebraicGeometry

/-! ## Linear combinations of double cosets -/

section HeckeCombination

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

/-- The element `∑_{g ∈ s} c(g) [K_c g K_c]` of the Hecke algebra of a compact open subgroup
`K_c` over a `k`-algebra `R`, for coefficients `c` in `k`. For `R = k` this is an arbitrary
element of the Hecke algebra over `k` supported on the double cosets of `s`; for other `R` it is
its image under extension of scalars. -/
def levelHeckeCombination (Kc : CompactOpenLevel G) {k : Type*} [CommRing k] (R : Type*)
    [CommRing R] [Algebra k R] (s : Finset G) (c : G → k) : LevelHeckeAlgebra R Kc.subgroup :=
  ∑ g ∈ s, algebraMap k R (c g) • (doubleCoset Kc g : LevelHeckeAlgebra R Kc.subgroup)

end HeckeCombination

/-! ## Powers of a group action in `ModuleCat` -/

/-- The action of `γ ^ k` is the `k`-th power of the action of `γ`. -/
theorem action_ρ_pow_asHom_hom {R : Type*} [Ring R] {Γ : Type*} [Monoid Γ]
    (X : Action (ModuleCat R) Γ) (γ : Γ) (k : ℕ) :
    (X.ρ (γ ^ k)).asHom.hom = (X.ρ γ).asHom.hom ^ k := by
  induction k with
  | zero => rw [pow_zero, pow_zero, map_one]; rfl
  | succ k ih =>
    rw [pow_succ, map_mul, pow_succ, ← ih]
    rfl

/-! ## The Harris CM tower at level `U` -/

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
/-- The ordinary level `K_U` of `U`. -/
local notation "KU" => (inverseOpposite U.obj).subgroup

set_option hygiene false in
/-- The tower `H^i(S, W)_λ ⊗_{K_λ} M` with its actions of `GG(A_f)` and `Gal(F̄/F)`. -/
local notation "towerScalars(" i ", " M ")" => cmHarrisLambdaTowerExtendScalars D C preservation
  composition unitCoherence associativity comparison symmetry stability square universality
  dualityNaturality polarizationStability compatibility h htor q ℓ ρ existence geometry
  hRigid lam i M

set_option hygiene false in
/-- The vectors `N^i_λ` of `H^i(S, W)_λ ⊗_{K_λ} K_λ` fixed by the ordinary level of `U`. -/
local notation "towerFixed(" i ")" =>
  fixedVectors (towerScalars(i, FiniteCompletion K lam.1)).V.representation KU

set_option hygiene false in
local notation "heckeMultiplicity(" i ")" => cmHarrisLambdaTowerHeckeMultiplicity D C preservation
  composition unitCoherence associativity comparison symmetry stability square universality
  dualityNaturality polarizationStability compatibility h htor q ℓ ρ existence geometry
  hRigid lam i (FiniteCompletion K lam.1) (τλ) U

set_option hygiene false in
/-- The chosen geometric Frobenius element of `Gal(F̄/F)` at the place `v` of `F`: the
restriction of the chosen geometric Frobenius lift along Mathlib's closure embedding. -/
local notation "frobAt(" v ")" =>
  localRestriction v (chosenClosureEmbedding (NumberField.FinitePlace.embedding (K := F) v))
    (geometricFrobeniusLift v)

/-! ## The Hecke–Galois trace on the fixed vectors of the tower -/

section Trace

variable (ℓ : Global.FinitePlace ℚ) [derivedInstances(ℓ)]
  [HasDerivedCategory.{wR} (ModuleCat.{0} (HarrisCoefficientIntegers K ℓ))]
  (lam : FinitePlacesAbove K ℓ)

local notation "Rλ" => FiniteCompletion K lam.1

/-- `tr(h_λ ∘ γ | N^i_λ)`: the trace over `K_λ` of `γ ∈ Gal(F̄/F)` followed by the Hecke
element `h = ∑_{g ∈ s} c(g) [K_U g K_U]` (with scalars extended to `K_λ`) on the vectors
`N^i_λ` of `H^i(S, W)_λ ⊗_{K_λ} K_λ` fixed by the ordinary level `K_U` of `U`. Under the
fixed-vector comparison `N^i_λ` is the level cohomology `H^i(S_U ×_F F̄, W)_λ`, and this is the
trace `tr(f × γ; H^i_λ)` of Kottwitz (1992), §5, printed p. 661. Lean's `LinearMap.trace` is `0`
when `N^i_λ` is not a finite free module; the statements using this trace assert or assume the
finiteness of `N^i_λ`. -/
def cmHarrisTowerFixedHeckeGaloisTrace (i : ℕ) (s : Finset D.rationalInvolution.FiniteAdelicPoints)
    (c : D.rationalInvolution.FiniteAdelicPoints → K) (γ : Field.absoluteGaloisGroup F) : Rλ :=
  LinearMap.trace Rλ (towerFixed(i))
    (DistribSMul.toLinearMap Rλ (towerFixed(i))
        (levelHeckeCombination (inverseOpposite U.obj) Rλ s c) ∘ₗ
      (fixedVectorsHeckeMap KU ((towerScalars(i, Rλ)).ρ γ).asHom).restrictScalars Rλ)

end Trace

set_option hygiene false in
local notation "heckeGaloisTrace(" i ", " s ", " c ", " γ ")" =>
  cmHarrisTowerFixedHeckeGaloisTrace D C preservation composition unitCoherence associativity
    comparison symmetry stability square universality dualityNaturality polarizationStability
    compatibility h htor q ρ existence geometry hRigid U ℓ lam i s c γ

/-! ## The isolating Hecke function -/

set_option linter.unusedVariables false in
/-- Kottwitz's isolating Hecke function `f_∞` (1992, §1, printed pp. 655–656) for `π_f` at the
ordinary level `K_U` of `U`, given as `h = ∑_{g ∈ s} c(g) [K_U g K_U]` with coefficients in `K`,
with a finite set `S₁` of primes:

* (trace) `tr(h | π_f^{K_U}) = 1`;
* (unit outside `S₁`) for every prime `p ∉ S₁`, every `g ∈ s` has `p`-component in the image of
  `K_U`, so that `h = h^p ⊗ 1_{K_p}` when `K_U = K^p K_p` (Kottwitz's condition (c));
* (isolation) for every coefficient place `λ`, degree `i`, field `M` over `K_λ` and irreducible
  admissible representation `τ'` of `GG(A_f)` over `M` not isomorphic to `π_f ⊗_K M` whose Hecke
  multiplicity space `Hom_{H(K_U)}(τ'^{K_U}, (H^i(S, W)_λ ⊗ M)^{K_U})` is nonzero, the image of
  `h` in the Hecke algebra over `M` acts by zero on `τ'^{K_U}`. -/
def IsCMHarrisKottwitzIsolatingHeckeDatum {V : Type} [AddCommGroup V] [Module K V]
    (πf : Representation K D.rationalInvolution.FiniteAdelicPoints V)
    (s : Finset D.rationalInvolution.FiniteAdelicPoints)
    (c : D.rationalInvolution.FiniteAdelicPoints → K) (S₁ : Finset ℕ) : Prop :=
  LinearMap.trace K (fixedVectors πf KU)
      (DistribSMul.toLinearMap K (fixedVectors πf KU)
        (levelHeckeCombination (inverseOpposite U.obj) K s c)) = 1 ∧
    (∀ (p : ℕ) [Fact p.Prime], p ∉ S₁ → ∀ g ∈ s,
      D.rationalInvolution.finiteLocalMap (rationalPrimePlace p) g ∈
        (inverseOpposite U.obj).subgroup.map
          (D.rationalInvolution.finiteLocalMap (rationalPrimePlace p)).toMonoidHom) ∧
    ∀ (ℓ : Global.FinitePlace ℚ) [derivedInstances(ℓ)]
      [HasDerivedCategory.{wR} (ModuleCat.{0} (HarrisCoefficientIntegers K ℓ))]
      (lam : FinitePlacesAbove K ℓ) (i : ℕ)
      (M : Type) [Field M] [Algebra K M] [Algebra (FiniteCompletion K lam.1) M]
      [IsScalarTower K (FiniteCompletion K lam.1) M]
      {V' : Type} [AddCommGroup V'] [Module M V']
      (τ' : Representation M D.rationalInvolution.FiniteAdelicPoints V'),
      Langlands.IsAdmissible τ' → Representation.IsIrreducible τ' →
      IsEmpty (τ'.Equiv ((Module.End.baseChangeHom K M V).toMonoidHom.comp πf)) →
      Nontrivial (cmHarrisLambdaTowerHeckeMultiplicity D C preservation composition
        unitCoherence associativity comparison symmetry stability square universality
        dualityNaturality polarizationStability compatibility h htor q ℓ ρ existence geometry
        hRigid lam i M τ' U).V →
      ∀ x : fixedVectors τ' KU, levelHeckeCombination (inverseOpposite U.obj) M s c • x = 0

set_option linter.unusedVariables false in
/-- **Kottwitz's isolating Hecke function** (1992, §1, printed p. 655, conditions (a)–(c),
printed pp. 655–656, and §5, printed p. 661), on the Harris CM tower at level `U`. Assume that
every nonzero element of `A` is a unit, that `3 ≤ n` or there is a real place other than the
distinguished one, that `ρ` is irreducible over `K̄`, and that `π_f` is an admissible
representation of `GG(A_f)` over `K`, irreducible over `K̄`, with a nonzero vector fixed by the
ordinary level `K_U` of `U`. Then there are an isolating Hecke function
`h = ∑_{g ∈ s} c(g) [K_U g K_U]` over `K` and a finite set `S₁` of primes
(`IsCMHarrisKottwitzIsolatingHeckeDatum`) such that for every coefficient place `λ` and degree
`i` the fixed vectors `N^i_λ` and the Hecke multiplicity space `W^i(π_f)_λ` are
finite-dimensional over `K_λ` and `tr(h_λ ∘ γ | N^i_λ) = tr(γ | W^i(π_f)_λ)` for every
`γ ∈ Gal(F̄/F)`. -/
def CMHarrisKottwitzIsolatingHeckeFunctionStatement : Prop :=
  ∀ (_hdiv : ∀ a : A, a ≠ 0 → IsUnit a)
    (_hn : 3 ≤ n ∨ ∃ τ, τ ≠ C.distinguished)
    (_hρ : Representation.IsIrreducible (LinearEquiv.automorphismGroup.toLinearMapMonoidHom.comp
      (ρ.act (AlgebraicClosure K))))
    {V : Type} [AddCommGroup V] [Module K V]
    (πf : Representation K D.rationalInvolution.FiniteAdelicPoints V)
    (_hadm : Langlands.IsAdmissible πf)
    (_hirr : Representation.IsIrreducible
      ((Module.End.baseChangeHom K (AlgebraicClosure K) V).toMonoidHom.comp πf))
    (_hfix : fixedVectors πf KU ≠ ⊥),
  ∃ (s : Finset D.rationalInvolution.FiniteAdelicPoints)
    (c : D.rationalInvolution.FiniteAdelicPoints → K) (S₁ : Finset ℕ),
    IsCMHarrisKottwitzIsolatingHeckeDatum.{wS, wR} D C preservation composition unitCoherence
      associativity comparison symmetry stability square universality dualityNaturality
      polarizationStability compatibility h htor q ρ existence geometry hRigid U πf s c S₁ ∧
    ∀ (ℓ : Global.FinitePlace ℚ) [derivedInstances(ℓ)]
      [HasDerivedCategory.{wR} (ModuleCat.{0} (HarrisCoefficientIntegers K ℓ))]
      (lam : FinitePlacesAbove K ℓ) (i : ℕ),
      Module.Finite (FiniteCompletion K lam.1) (towerFixed(i)) ∧
      Module.Finite (FiniteCompletion K lam.1) (heckeMultiplicity(i)).V ∧
      ∀ γ : Field.absoluteGaloisGroup F,
        heckeGaloisTrace(i, s, c, γ) =
          LinearMap.trace (FiniteCompletion K lam.1) (heckeMultiplicity(i)).V
            ((heckeMultiplicity(i)).ρ γ).asHom.hom

/-! ## The Hecke-projected power-trace identity at a place -/

section AtPlace

variable (ℓ : Global.FinitePlace ℚ) [derivedInstances(ℓ)]
  [HasDerivedCategory.{wR} (ModuleCat.{0} (HarrisCoefficientIntegers K ℓ))]
  (lam : FinitePlacesAbove K ℓ)

local notation "Rλ" => FiniteCompletion K lam.1
local notation "degrees" => Fin (2 * (n - 1) + 1)

/-- Kottwitz's (5.5) for the Hecke-projected cohomology at the place `v` of `F`: the fixed
vectors `N^i_λ` are finite-dimensional over `K_λ` for `i ≤ 2(n - 1)`, and there are an embedding
`j : K_λ → ℂ` and `N` such that for all `k ≥ N`
`∑_{i ≤ 2(n - 1)} (-1)^i j(tr(h_λ ∘ Φ_v^k | N^i_λ)) = a · ∑_{roots z of P} z^k`, for the Hecke
element `h = ∑_{g ∈ s} c(g) [K_U g K_U]` and the chosen geometric Frobenius `Φ_v`. -/
def CMHarrisKottwitzHeckeTraceAt (s : Finset D.rationalInvolution.FiniteAdelicPoints)
    (c : D.rationalInvolution.FiniteAdelicPoints → K) (v : Global.FinitePlace F) (a : ℤ)
    (P : Polynomial K) : Prop :=
  (∀ i : degrees, Module.Finite Rλ (towerFixed(i.val))) ∧
    ∃ (j : Rλ →+* ℂ) (N : ℕ), ∀ k ≥ N,
      ∑ i : degrees, (-1 : ℂ) ^ i.val * j (heckeGaloisTrace(i.val, s, c, frobAt(v) ^ k)) =
        (a : ℂ) * rootPowerSum (P.map (j.comp (algebraMap K Rλ))) k

end AtPlace

set_option hygiene false in
local notation "heckeTraceAt(" s ", " c ", " v ", " a' ", " P ")" =>
  CMHarrisKottwitzHeckeTraceAt D C preservation composition unitCoherence associativity
    comparison symmetry stability square universality dualityNaturality polarizationStability
    compatibility h htor q ρ existence geometry hRigid U ℓ lam s c v a' P

/-! ## From the Hecke-projected identity to the power-trace identity -/

section Reduction

variable (ℓ : Global.FinitePlace ℚ) [derivedInstances(ℓ)]
  [HasDerivedCategory.{wR} (ModuleCat.{0} (HarrisCoefficientIntegers K ℓ))]
  (lam : FinitePlacesAbove K ℓ) {V : Type} [AddCommGroup V] [Module K V]
  (πf : Representation K D.rationalInvolution.FiniteAdelicPoints V)

local notation "Rλ" => FiniteCompletion K lam.1

set_option hygiene false in
local notation "traceAt(" v ", " a' ", " P ")" =>
  CMHarrisKottwitzAtPlaceTrace D C preservation composition unitCoherence associativity
    comparison symmetry stability square universality dualityNaturality polarizationStability
    compatibility h htor q ρ existence geometry hRigid U ℓ lam πf v a' P

/-- If `h` projects the Hecke–Galois traces on the fixed vectors of the tower onto the Hecke
multiplicity spaces in every degree, the Hecke-projected identity at `v` gives the power-trace
identity `CMHarrisKottwitzAtPlaceTrace` at `v`, with the multiplicity spaces themselves and
their chosen geometric Frobenius as models. -/
theorem cmHarrisKottwitzAtPlaceTrace_of_heckeTraceAt
    (s : Finset D.rationalInvolution.FiniteAdelicPoints)
    (c : D.rationalInvolution.FiniteAdelicPoints → K)
    (hproj : ∀ i : ℕ, Module.Finite Rλ (heckeMultiplicity(i)).V ∧
      ∀ γ : Field.absoluteGaloisGroup F,
        heckeGaloisTrace(i, s, c, γ) =
          LinearMap.trace Rλ (heckeMultiplicity(i)).V ((heckeMultiplicity(i)).ρ γ).asHom.hom)
    (v : Global.FinitePlace F) (a : ℤ) (P : Polynomial K)
    (htr : heckeTraceAt(s, c, v, a, P)) : traceAt(v, a, P) := by
  obtain ⟨-, j, N, hN⟩ := htr
  refine ⟨j, fun i => (heckeMultiplicity(i.val)).V, fun i => (hproj i.val).1,
    fun i => ((heckeMultiplicity(i.val)).ρAut (frobAt(v))).asIso.toLinearEquiv,
    ⟨N, fun k hk => ?_⟩, fun i _ => ⟨LinearEquiv.refl _ _, rfl⟩⟩
  rw [← hN k hk]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [complexPowerTrace, (hproj i.val).2, action_ρ_pow_asHom_hom]
  rfl

end Reduction

end Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel
