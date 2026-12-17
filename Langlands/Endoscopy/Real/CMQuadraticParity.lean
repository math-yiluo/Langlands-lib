import Langlands.ClassFieldTheory.Global.QuadraticIdeleNormObstruction
import Mathlib.NumberTheory.NumberField.InfinitePlace.TotallyRealComplex

/-! # The quadratic obstruction to consecutive real degrees in Appendix E.3 -/

noncomputable section
set_option autoImplicit false

open NumberField IsDedekindDomain Langlands.ClassFieldTheory.Global
open scoped NumberField

namespace Langlands.Endoscopy.Real.Unitary

universe u

abbrev Prime (K : Type u) [Field K] [NumberField K] := HeightOneSpectrum (𝓞 K)

section Local

variable (K E : Type u) [Field K] [NumberField K] [Field E] [NumberField E]
  [Algebra K E] [Algebra.IsQuadraticExtension K E]

/-- No ramification at any prime over `v`, including split primes. -/
def Unramified (v : Prime K) : Prop :=
  ∀ w : Prime E, w.asIdeal.LiesOver v.asIdeal → Algebra.IsUnramifiedAt (𝓞 K) w.asIdeal

/-- The character of the quadratic extension at one infinite place. -/
def omegaArch (v : InfinitePlace K) : v.Completionˣ →* ℂ :=
  (quadraticIdeleNormSign K E).comp (IdeleGroup.infinitePlaceIdele v)

/-- The character of the quadratic extension at one finite place. -/
def omegaFin (v : Prime K) : (v.adicCompletion K)ˣ →* ℂ :=
  (quadraticIdeleNormSign K E).comp (IdeleGroup.finitePlaceIdele v)

/-- Local norm kernels and restricted product evaluation for the actual Artin character. -/
structure CharacterLaws : Prop where
  kernel : ∀ v : Prime K, ∀ x : (v.adicCompletion K)ˣ,
    omegaFin K E v x = 1 ↔ x ∈ (localTensorNorm (K := K) (L := E) v).range
  units : ∀ v : Prime K, Unramified K E v ↔
    (v.adicCompletionIntegers K).units ≤ (localTensorNorm (K := K) (L := E) v).range
  product : ∀ (x : IdeleGroup K) (S : Finset (Prime K)),
    (∀ v ∉ S, omegaFin K E v (IdeleGroup.finiteComponent v x) = 1) →
    quadraticIdeleNormSign K E x =
      (∏ v : InfinitePlace K, omegaArch K E v (IdeleGroup.infiniteComponent v x)) *
      ∏ v ∈ S, omegaFin K E v (IdeleGroup.finiteComponent v x)

/-- The character is trivial on all diagonal field units. -/
theorem omegaPrincipal (a : Kˣ) :
    quadraticIdeleNormSign K E (IdeleGroup.principalIdele K a) = 1 := by
  have h := (quadraticIdeleNormObstruction_eq_one_iff K E
    (IdeleGroup.principalIdele K a)).mpr ⟨a, 1, by simp⟩
  unfold quadraticIdeleNormSign
  rw [MonoidHom.comp_apply, h, map_one]

variable [IsTotallyReal K] [IsTotallyComplex E]

/-- All infinite places count once in this base field. -/
theorem realCount : Fintype.card (InfinitePlace K) = Module.finrank ℚ K := by
  rw [InfinitePlace.card_eq_nrRealPlaces_add_nrComplexPlaces,
    IsTotallyReal.nrComplexPlaces_eq_zero, add_zero, IsTotallyReal.finrank]

/-- Complexification above every real place supplies one minus sign per place. -/
theorem archProduct :
    (∏ v : InfinitePlace K, omegaArch K E v (-1)) = (-1 : ℂ) ^ Module.finrank ℚ K := by
  have h (v : InfinitePlace K) : omegaArch K E v (-1) = -1 :=
    quadraticIdeleNormSign_infinitePlaceIdele_neg_one K E v
      (InfinitePlace.isRamified_iff.mpr
        ⟨IsTotallyComplex.isComplex _, IsTotallyReal.isReal _⟩)
  simp only [h, Finset.prod_const, Finset.card_univ, realCount]

/-- Evaluate the restricted product on the principal idèle of `-1`. -/
theorem minusOneBridge (laws : CharacterLaws K E) (S : Finset (Prime K))
    (outside : ∀ v ∉ S, Unramified K E v) :
    (-1 : ℂ) ^ Module.finrank ℚ K * (∏ v ∈ S, omegaFin K E v (-1)) = 1 := by
  have hi (v : InfinitePlace K) :
      IdeleGroup.infiniteComponent v (IdeleGroup.principalIdele K (-1)) = -1 := by
    apply Units.ext
    change algebraMap K v.Completion (-1) = -1
    rw [map_neg, map_one]
  have hf (v : Prime K) :
      IdeleGroup.finiteComponent v (IdeleGroup.principalIdele K (-1)) = -1 := by
    apply Units.ext
    change algebraMap K (v.adicCompletion K) (-1) = -1
    rw [map_neg, map_one]
  have ho (v : Prime K) (hv : v ∉ S) :
      omegaFin K E v (IdeleGroup.finiteComponent v (IdeleGroup.principalIdele K (-1))) = 1 := by
    rw [hf, laws.kernel]
    apply (laws.units v).mp (outside v hv)
    rw [Submonoid.mem_units_iff]
    constructor
    · exact (v.adicCompletionIntegers K).neg_mem 1 (one_mem _)
    · rw [inv_neg, inv_one]
      exact (v.adicCompletionIntegers K).neg_mem 1 (one_mem _)
  have h := laws.product (IdeleGroup.principalIdele K (-1)) S ho
  simp only [hi, hf, omegaPrincipal, archProduct] at h
  exact h.symm

/-- In particular the all-spherical CM strategy can only use even degrees. -/
theorem evenDegree (laws : CharacterLaws K E) (everywhere : ∀ v, Unramified K E v) :
    Even (Module.finrank ℚ K) := by
  apply (neg_one_pow_eq_one_iff_even (show (-1 : ℂ) ≠ 1 by norm_num)).mp
  simpa only [Finset.prod_empty, mul_one] using
    minusOneBridge K E laws ∅ (fun v _ => everywhere v)

/-- A single retained place in degree three has a prescribed value and must ramify. -/
theorem cubicException (laws : CharacterLaws K E) (hd : Module.finrank ℚ K = 3)
    (v : Prime K) (outside : ∀ w ∉ ({v} : Finset (Prime K)), Unramified K E w) :
    omegaFin K E v (-1) = -1 ∧ ¬ Unramified K E v := by
  have h := minusOneBridge K E laws {v} outside
  rw [hd, Finset.prod_singleton] at h
  constructor
  · norm_num at h
    exact neg_eq_iff_eq_neg.mp h
  · intro hv
    have he := evenDegree K E laws fun w => by
      by_cases hw : w = v
      · exact hw.symm ▸ hv
      · exact outside w (by simp [hw])
    rw [hd] at he
    exact (by decide : ¬ Even 3) he

end Local

/-- Local class field and restricted product inputs used for CM fields. -/
def CMQuadraticCharacterStatement : Prop :=
  ∀ (K E : Type u) [Field K] [NumberField K] [IsTotallyReal K]
    [Field E] [NumberField E] [IsTotallyComplex E] [Algebra K E]
    [Algebra.IsQuadraticExtension K E], CharacterLaws K E

/-- Degree two with no finite sign, degree three with one compensating sign. -/
example : (-1 : ℂ) ^ 2 * (∏ _ : Empty, (-1 : ℂ)) = 1 ∧
    (-1 : ℂ) ^ 3 * (∏ _ : Unit, (-1 : ℂ)) = 1 := by norm_num

/-- The equations from degrees `d` and `d+2` with one common auxiliary scalar. -/
def EvenDegreeEquations (d : ℕ) (c b : ℂ) : Prop :=
  c * b ^ (d - 1) = 1 ∧ c * b ^ (d + 1) = 1

theorem twoEvenSolutions (d : ℕ) (hd : 2 ≤ d) (he : Even d) :
    EvenDegreeEquations d 1 1 ∧ EvenDegreeEquations d (-1) (-1) ∧
    ((1, 1) : ℂ × ℂ) ≠ (-1, -1) := by
  have hp : (-1 : ℂ) ^ d = 1 := he.neg_one_pow
  have hm : (-1 : ℂ) * (-1) ^ (d - 1) = 1 := by
    rw [← pow_succ', Nat.sub_add_cancel (by omega : 1 ≤ d), hp]
  exact ⟨by simp [EvenDegreeEquations], ⟨hm, by rw [pow_succ, hp]; norm_num⟩, by norm_num⟩

/-- No identification of the auxiliary parameters is used here. -/
theorem normalizedAuxiliaries {A : Type*} [Fintype A] (c : ℂ) (b : A → ℂ)
    (hp : c * (∏ a, b a) = 1) (hb : ∀ a, b a = 1) : c = 1 := by
  simpa only [hb, Finset.prod_const_one, mul_one] using hp

end Langlands.Endoscopy.Real.Unitary
