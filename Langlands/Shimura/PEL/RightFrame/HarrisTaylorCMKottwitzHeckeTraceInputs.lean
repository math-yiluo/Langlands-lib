import Langlands.Shimura.PEL.HarrisTaylorCMKottwitzIsolatingHeckeFunction
import Langlands.Shimura.PEL.RightFrame.HarrisTaylorCMKottwitzPowerTraceReduction
import Mathlib.Algebra.Polynomial.Lifts
import Mathlib.FieldTheory.Galois.Infinite

/-! # Kottwitz's (5.1)–(5.5) for the Hecke-projected cohomology, with the right-frame polynomial

Kottwitz (1992) proves (5.5) for an irreducible admissible `π_f` with nonzero vectors fixed by
his level `K` in two steps. He first fixes an isolating Hecke function `f^∞` (§1, printed
pp. 655–656), and then (§5, printed pp. 661–663) computes `tr(f^∞ × Φ^j; H_λ)` through the
point count (5.1), the fundamental lemma (5.2), the trace formula (5.3) and the spectral
isolation (5.4).

The first step is `CMHarrisKottwitzIsolatingHeckeFunctionStatement` (module
`Langlands.Shimura.PEL.HarrisTaylorCMKottwitzIsolatingHeckeFunction`). This module states the
second step on the Harris CM tower at the level `U`, with the right-frame Kottwitz polynomial
`IsKottwitzFramePolynomial` at the places of the unramified charts:

* `RightFrame.CMHarrisKottwitzHeckeTraceStatement`: for every isolating Hecke function `h` for
  `π_f`, the Hecke-projected power-trace identity `CMHarrisKottwitzHeckeTraceAt` holds at the
  places of an auxiliary clause and at the chart places, with one integer `a` and one finite
  set `S` of primes.

The theorem `RightFrame.cmHarrisKottwitzFixedVectorPowerTrace_of_heckeTrace` derives
`RightFrame.CMHarrisKottwitzFixedVectorPowerTraceStatement` from the two steps. See
`HarrisTaylorCMKottwitzHeckeTraceInputs.md` in this directory.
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
open Langlands.GaloisRepresentation (chosenClosureEmbedding)
open Langlands.Shimura.DecompositionGroupAction (geometricFrobenius)
open Langlands.Shimura.KottwitzUnramified (UnramifiedChart LocalPoints SqrtPrime)
open Langlands.Shimura.KottwitzDual (IsKottwitzFramePolynomial)
open Langlands.Cohomology.Weights
open Langlands.AlgebraicGeometry

/-! ## Coefficient descent at an auxiliary place -/

private theorem rootPowerSum_map_of_splits {L M : Type*} [Field L] [Field M]
    {Q : Polynomial L} (hQ : Q.Splits) (f : L →+* M) (k : ℕ) :
    rootPowerSum (Q.map f) k = f (rootPowerSum Q k) := by
  simp only [rootPowerSum, hQ.roots_map f, map_multiset_sum, Multiset.map_map,
    Function.comp_def, map_pow]

/-- In the coefficient-descent step for the auxiliary clause of the power-trace identity,
a split Frobenius polynomial over a Galois extension descends once the power sums belong
to the coefficient field in all sufficiently large degrees. The descended polynomial
has the original degree, is monic, and has nonzero constant term. -/
theorem exists_polynomial_map_eq_of_eventual_rootPowerSum_mem_range
    {K Ω : Type*} [Field K] [Field Ω] [CharZero Ω] [Algebra K Ω] [IsGalois K Ω]
    (Q : Polynomial Ω) (hQ : Q.Monic) (hsplit : Q.Splits) (h0 : Q.eval 0 ≠ 0) {N : ℕ}
    (hrange : ∀ k ≥ N, rootPowerSum Q k ∈ Set.range (algebraMap K Ω)) :
    ∃ P : Polynomial K, P.map (algebraMap K Ω) = Q ∧
      P.Monic ∧ P.natDegree = Q.natDegree ∧ P.eval 0 ≠ 0 := by
  have hinv (σ : Ω ≃ₐ[K] Ω) : Q.map σ.toRingHom = Q := by
    have hmap := hQ.map σ.toRingHom
    have hmap0 : (Q.map σ.toRingHom).eval 0 ≠ 0 := by
      rw [eval_zero_map]
      exact (_root_.map_ne_zero σ.toRingHom).2 h0
    have hroots : (Q.map σ.toRingHom).roots = Q.roots := by
      refine multiset_eq_of_eventual_powerSums_eq
        (fun h => hmap0 ((mem_roots hmap.ne_zero).mp h))
        (fun h => h0 ((mem_roots hQ.ne_zero).mp h)) (N := N) ?_
      intro k hk
      change rootPowerSum (Q.map σ.toRingHom) k = rootPowerSum Q k
      rw [rootPowerSum_map_of_splits hsplit]
      obtain ⟨x, hx⟩ := hrange k hk
      rw [← hx]
      exact σ.commutes x
    calc
      Q.map σ.toRingHom = ((Q.map σ.toRingHom).roots.map fun a => X - C a).prod :=
        (hsplit.map σ.toRingHom).eq_prod_roots_of_monic hmap
      _ = (Q.roots.map fun a => X - C a).prod := by rw [hroots]
      _ = Q := (hsplit.eq_prod_roots_of_monic hQ).symm
  obtain ⟨P, hP⟩ := (mem_lifts Q).mp <| (lifts_iff_coeff_lifts Q).mpr fun i => by
    apply (InfiniteGalois.mem_range_algebraMap_iff_fixed (k := K) (Q.coeff i)).mpr
    intro σ
    have hcoeff := congrArg (fun R : Polynomial Ω => R.coeff i) (hinv σ)
    rw [coeff_map] at hcoeff
    exact hcoeff
  refine ⟨P, hP, monic_map_iff.mp (hP ▸ hQ), ?_, ?_⟩
  · rw [← hP, natDegree_map]
  · intro h
    exact h0 (by rw [← hP, eval_zero_map, h, map_zero])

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
/-- The place `v` of `F` determined by `θ`, via `Φ τ₁ : F → ℂ`. -/
local notation "vθ" => (harrisPlace p₀ θ (Φ C.distinguished)).1

set_option hygiene false in
local notation "heckeTraceAt(" s ", " c ", " v ", " a' ", " P ")" =>
  CMHarrisKottwitzHeckeTraceAt D C preservation composition unitCoherence associativity
    comparison symmetry stability square universality dualityNaturality polarizationStability
    compatibility h htor q ρ existence geometry hRigid U ℓ lam s c v a' P

/-! ## The Hecke-projected trace identity with the right-frame polynomial -/

set_option linter.unusedVariables false in
/-- **Kottwitz (1992), (5.1)–(5.5)**, for the Hecke-projected cohomology of the Harris CM tower
at level `U`, with the right-frame Kottwitz polynomial at the chart places. Under the
hypotheses of `RightFrame.CMHarrisKottwitzFixedVectorPowerTraceStatement`, for every isolating
Hecke function `h = ∑_{g ∈ s} c(g) [K_U g K_U]` with set `S₁`
(`IsCMHarrisKottwitzIsolatingHeckeDatum`), there are an integer `a` and a finite set `S` of
primes such that the following hold. On the full moduli scheme the spectral coefficient
is `|ker¹(ℚ, G)| · a(π_f)`, with `a(π_f)` for one canonical copy (printed p. 657).

* for every coefficient place `λ` above `ℓ` and every finite set `T` of finite places of `ℚ`,
  there are a place `p ∉ T` with `p ≠ ℓ`, a place `v` of `F` above `p` and a monic `P` of
  positive degree with nonzero constant term with `CMHarrisKottwitzHeckeTraceAt` at `v`;
* at every prime `p₀ ∉ S` satisfying the chart hypotheses of
  `RightFrame.CMHarrisKottwitzFixedVectorPowerTraceStatement`, for every right-frame Kottwitz
  polynomial `P` of `π_{p₀}` (`IsKottwitzFramePolynomial`) at `v = vθ` and every coefficient
  place above `ℓ ≠ p₀`, `CMHarrisKottwitzHeckeTraceAt` holds at `vθ` with `a` and `P`. -/
def CMHarrisKottwitzHeckeTraceStatement : Prop :=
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

/-! ## The reduction -/

set_option maxHeartbeats 1600000 in
/-- Kottwitz's isolating Hecke function and the Hecke-projected trace identity with the
right-frame polynomial give `RightFrame.CMHarrisKottwitzFixedVectorPowerTraceStatement`: the
integer `a` and the set `S` are those of the trace identity for the isolating function, and at
each place the models are the Hecke multiplicity spaces with their chosen geometric Frobenius
(`cmHarrisKottwitzAtPlaceTrace_of_heckeTraceAt`). -/
theorem cmHarrisKottwitzFixedVectorPowerTrace_of_heckeTrace
    (hiso : CMHarrisKottwitzIsolatingHeckeFunctionStatement.{wS, wR} D C preservation
      composition unitCoherence associativity comparison symmetry stability square universality
      dualityNaturality polarizationStability compatibility h htor q ρ existence geometry
      hRigid U)
    (htrace : CMHarrisKottwitzHeckeTraceStatement.{wS, wR} D C preservation composition
      unitCoherence associativity comparison symmetry stability square universality
      dualityNaturality polarizationStability compatibility h htor q ρ existence geometry
      hRigid U) :
    CMHarrisKottwitzFixedVectorPowerTraceStatement.{wS, wR} D C preservation composition
      unitCoherence associativity comparison symmetry stability square universality
      dualityNaturality polarizationStability compatibility h htor q ρ existence geometry
      hRigid U := by
  intro hdiv hn hρ V _ _ πf hadm hirr hfix
  obtain ⟨s, c, S₁, hdatum, hproj⟩ := hiso hdiv hn hρ πf hadm hirr hfix
  obtain ⟨a, S, haux, hchart⟩ := htrace hdiv hn hρ πf hadm hirr hfix s c S₁ hdatum
  refine ⟨a, S, fun ℓ _ _ lam T => ?_, fun p₀ hp hp₀ hunr c' hlevel πp hπp θ sq P hP ℓ _ _ lam
    hℓ => ?_⟩
  · obtain ⟨p, v, hpT, hℓp, P, hPm, hPdeg, hP0, htr⟩ := haux ℓ lam T
    exact ⟨p, v, hpT, hℓp, P, hPm, hPdeg, hP0,
      cmHarrisKottwitzAtPlaceTrace_of_heckeTraceAt D C preservation composition unitCoherence
        associativity comparison symmetry stability square universality dualityNaturality
        polarizationStability compatibility h htor q ρ existence geometry hRigid U ℓ lam πf s c
        (fun i => ⟨(hproj ℓ lam i).2.1, (hproj ℓ lam i).2.2⟩) v.1 a P htr⟩
  · exact cmHarrisKottwitzAtPlaceTrace_of_heckeTraceAt D C preservation composition
      unitCoherence associativity comparison symmetry stability square universality
      dualityNaturality polarizationStability compatibility h htor q ρ existence geometry hRigid
      U ℓ lam πf s c (fun i => ⟨(hproj ℓ lam i).2.1, (hproj ℓ lam i).2.2⟩) _ a P
      (@hchart p₀ hp hp₀ hunr c' hlevel πp hπp θ sq P hP ℓ _ _ lam hℓ)

end Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel.RightFrame
