import Langlands.Galois.CoefficientIdentification
import Langlands.Galois.FinitePlaceResidueCharacteristic
import Langlands.Galois.QuadraticFrobeniusPatching.Arithmetic
import Langlands.Shimura.PEL.HarrisKottwitzPointCountGeometry
import Langlands.Shimura.Unitary.HarrisClozelChartLevels
import Langlands.Shimura.Unitary.KottwitzSplitChartPoints
import StacksFrontier.Homology.Injectives.DerivedCategory.Existence

/-! # Local comparisons for the cohomological transfer -/

noncomputable section

universe v w

set_option autoImplicit false

namespace Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel.RightFrame

open _root_.CategoryTheory _root_.Algebra _root_.Polynomial Filter NumberField
open Langlands.Global AdelicFunctoriality Langlands.GaloisRepresentation
open Langlands.GaloisRepresentation.QuadraticFrobeniusPatching
open Langlands.Shimura.KottwitzUnramified Langlands.Shimura.CompactOpenLevel
open Langlands.Shimura.PEL.KottwitzPointCount
open scoped NumberField Valued

/-- Choose derived categories in a prescribed morphism universe for the module
and sheaf categories with small morphisms used by the trace identity. -/
@[instance_reducible]
def smallHomDerivedCategory (C : Type*) [Category.{v} C] [Abelian C]
    [IsGrothendieckAbelian.{0} C] : HasDerivedCategory.{w} C := by
  letI : HasDerivedCategory.{0} C := Stacks.Injectives.hasDerivedCategory_of_isGrothendieckAbelian C
  letI : LocallySmall.{w} (DerivedCategory C) := locallySmall_max.{w}
  exact MorphismProperty.hasLocalizationOfLocallySmall _ DerivedCategory.Q

section Primes

variable {K : Type} [Field K] [NumberField K]

omit [NumberField K] in
theorem natCast_residueCharacteristic_mem (w : Global.FinitePlace K) :
    (residueCharacteristic w : 𝓞 K) ∈ w.asIdeal := by
  rw [← Ideal.Quotient.eq_zero_iff_mem, map_natCast]
  exact CharP.cast_eq_zero (𝓞 K ⧸ w.asIdeal) (residueCharacteristic w)

/-- Fixing the complex embedding, vary the embedding of `ℂ` into `ℚ̄_p` to
realize any specified finite place above `p`. -/
theorem exists_harrisPlace_eq (p : ℕ) [Fact p.Prime] (ι : K →+* ℂ)
    (w : Global.FinitePlace K) (hw : (p : 𝓞 K) ∈ w.asIdeal) :
    ∃ θ : ℂ →+* PadicAlgCl p, w = (harrisPlace p θ ι).1 := by
  let θ₀ := (padicAlgClComplexEquiv p).symm.toRingHom
  have hrange : w ∈ Set.range (harrisPrime p θ₀ (K := K)) := by
    rw [range_harrisPrime]
    exact hw
  obtain ⟨τ, hτ⟩ := hrange
  obtain ⟨e, he⟩ := exists_padicAlgClComplexEquiv_extending p (θ₀.comp τ) ι
  have hcomp (x : K) : e.symm.toRingHom (ι x) = θ₀ (τ x) := by
    change e.symm (ι x) = θ₀ (τ x)
    rw [← he x, RingEquiv.symm_apply_apply]
    rfl
  refine ⟨e.symm.toRingHom, hτ.symm.trans ?_⟩
  apply IsDedekindDomain.HeightOneSpectrum.ext
  simp only [harrisPlace_val, harrisPrime_asIdeal]
  ext x
  simp only [mem_embeddingIdeal, harrisValuation_apply, hcomp]

/-- Excluding finitely many residue characteristics excludes finitely many finite places. -/
theorem eventually_residueCharacteristic_not_mem (bad : Finset ℕ) :
    ∀ᶠ w : Global.FinitePlace K in cofinite, residueCharacteristic w ∉ bad := by
  let primes : Set ℕ := {p | p ∈ bad ∧ p.Prime}
  have hprimes : primes.Finite := bad.finite_toSet.subset fun _ hp => hp.1
  have hfinite := hprimes.biUnion (t := fun p => {w : Global.FinitePlace K |
    residueCharacteristic w = p}) fun p hp => finite_setOf_residueCharacteristic_eq K hp.2.ne_zero
  refine eventually_cofinite.mpr (hfinite.subset ?_)
  intro w hw
  have hmem : residueCharacteristic w ∈ bad := by
    simpa only [Set.mem_ofPred_eq, not_not] using hw
  exact Set.mem_iUnion₂_of_mem ⟨hmem, CharP.prime_ringChar (𝓞 K ⧸ w.asIdeal)⟩ rfl

end Primes

section Conjugation

variable {E F : Type} [Field E] [NumberField E] [IsTotallyReal E]
  [Field F] [NumberField F] [IsTotallyComplex F]
  [Algebra E F] [IsQuadraticExtension E F]

omit [NumberField E] in
/-- The place of the Frobenius in the Lefschetz trace is the conjugate of
the count place, with conjugation read as pullback of a finite place. -/
theorem finitePlaceEquiv_harrisPlace_conjugatedBase {p : ℕ} [Fact p.Prime]
    (θ : ℂ →+* PadicAlgCl p) (i : F →+* ℂ) :
    finitePlaceEquiv (cmConjugation E F).toRingEquiv (harrisPlace p θ i).1 =
      (harrisPlace p (θ.comp (starRingEnd ℂ)) i).1 := by
  have h := harrisPlace_conjugatedBase (E := E) θ i
  have h' := congrArg (placeConj (E := E) (rationalPrimePlace p)) h
  rw [placeConj_placeConj] at h'
  rw [h']
  rfl

/-- Pulling a representation back by CM conjugation transfers its Euler polynomial
from the conjugate finite place. -/
theorem hasEulerPolynomialAt_pullback_cmConjugation {M : Type} [Field M] [TopologicalSpace M]
    (A : Objects F M) (p : Global.FinitePlace ℚ) (v : FinitePlacesAbove F p) {Q : M[X]}
    (hA : HasEulerPolynomialAt A (finitePlaceEquiv (cmConjugation E F).toRingEquiv v.val) Q) :
    HasEulerPolynomialAt (pullback (cmConjugation E F).toRingEquiv.toRingHom A) v.val Q := by
  let σ := cmConjugation E F
  let v' := finitePlaceEquiv σ.toRingEquiv v.val
  let g := finiteCompletionEquiv σ.toRingEquiv v.val
  let : IsScalarTower ℚ E F := IsScalarTower.of_algebraMap_eq' (Subsingleton.elim _ _)
  let σ₀ : F ≃ₐ[ℚ] F := σ.restrictScalars ℚ
  let : v'.asIdeal.LiesOver p.asIdeal :=
    Langlands.ClassFieldTheory.Global.IdeleGaloisDescentProof.liesOver_finitePlaceEquiv σ₀ p v.val
  have hnorm (w : Global.FinitePlace F) [w.asIdeal.LiesOver p.asIdeal] :
      residueCardinality w = residueCardinality p ^ w.asIdeal.inertiaDeg (𝓞 ℚ) := by
    let := w.isPrime
    exact (Ideal.absNorm_pow_inertiaDeg p.asIdeal w.asIdeal).symm
  have hcard : residueCardinality v.val = residueCardinality v' := by
    rw [hnorm v.val, hnorm v']
    exact congrArg (residueCardinality p ^ ·)
      ((inertiaDeg_finitePlaceEquiv_algEquiv σ₀ v.val).symm)
  have hg (x : FiniteCompletion F v') : ‖g x‖ ≤ 1 ↔ ‖x‖ ≤ 1 := by
    simpa only [Valued.toNormedField.norm_le_one_iff,
      IsDedekindDomain.HeightOneSpectrum.mem_adicCompletionIntegers] using
      finiteCompletionEquiv_integral σ.toRingEquiv v.val x
  have halg := isAlgebraic_of_surjective g.toRingHom g.surjective
  obtain ⟨hur, b, hb, hQ⟩ := hA
  let a := geometricFrobeniusLift v.val
  have ha := geometricFrobeniusLift_spec v.val
  refine ⟨isUnramifiedAt_pullback g.toRingHom σ.toRingEquiv.toRingHom
    (finiteCompletionEquiv_coe σ.toRingEquiv v.val) hg halg hur, a, ha, ?_⟩
  have h := eulerPolynomial_pullback_pow g.toRingHom σ.toRingEquiv.toRingHom
    (finiteCompletionEquiv_coe σ.toRingEquiv v.val) hg halg hur 1
    (by simpa only [pow_one] using hcard) ha hb
  have h' : eulerPolynomial (atFinitePlace v.val (pullback σ.toRingEquiv.toRingHom A)) a =
      eulerPolynomial (atFinitePlace v' A) b := by
    simpa only [pow_one] using h
  exact h'.trans hQ

end Conjugation

end Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel.RightFrame
