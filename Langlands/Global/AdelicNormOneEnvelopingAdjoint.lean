import Langlands.Global.AdelicNormOneAmbientWordAdjoint
import Langlands.Global.AdelicUniformDirectionalGrowth
import Langlands.Automorphic.GroupSchemeInvariantFormsComparison
import Langlands.Algebra.ComplexifiedEnvelopingAdjoint

/-! # The actual enveloping adjoint on norm-one adelic pairings -/

noncomputable section

open AlgebraicGeometry CategoryTheory NumberField MeasureTheory Set
open scoped CategoryTheory.MonObj Manifold ContDiff TensorProduct Classical Pointwise

set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.Global

open GroupScheme AdelicGroupPoints InfiniteAdelicGroupPoints Automorphic.GroupSchemeFunctions
  Langlands.Geometry.Manifold Langlands.Archimedean.InfinitesimalCharacter

variable {F : Type} [Field F] [NumberField F]
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffine G.X.left]
  {d : ℕ} (hsmooth : SmoothOfRelativeDimension d G.X.hom)

local notation "A" => AdelicGroupPoints F G
local notation "G∞" => InfiniteAdelicGroupPoints F G
local notation "W" => smoothModel F d
local notation "IG" => 𝓘(ℝ, W)
local notation "LieG" => GroupLieAlgebra IG G∞
local notation "U" => AdelicEnvelopingAlgebra F G hsmooth
local notation "Z" => AdelicEnvelopingCenter F G hsmooth
local notation "word" => adelicDirectionalWordEnveloping hsmooth

/-- The Hermitian adjoint on the actual adelic archimedean enveloping algebra. -/
def adelicEnvelopingAdjoint : U →ₛₗ[starRingEnd ℂ] U :=
  letI := fun v : InfinitePlace F => InfinitePlaceGroupPoints.completionRCLike F v
  letI := smoothChartedSpace F G hsmooth
  letI := smoothLieGroup F G hsmooth
  letI : LieGroup IG (minSmoothness ℝ 3) G∞ := LieGroup.of_le (n := ∞) (by simp)
  Algebra.complexifiedEnvelopingAdjoint LieG

local notation "adj" => adelicEnvelopingAdjoint hsmooth

theorem adelicEnvelopingAdjoint_mem_center {u : U} (hu : u ∈ Subalgebra.center ℂ U) :
    adj u ∈ Subalgebra.center ℂ U := by
  let := fun v : InfinitePlace F => InfinitePlaceGroupPoints.completionRCLike F v
  let := smoothChartedSpace F G hsmooth
  let := smoothLieGroup F G hsmooth
  let : LieGroup IG (minSmoothness ℝ 3) G∞ := LieGroup.of_le (n := ∞) (by simp)
  exact Algebra.complexifiedEnvelopingAdjoint_mem_center LieG hu

/-- The actual enveloping adjoint restricted to the associative centre. -/
def adelicCenterAdjoint (z : Z) : Z :=
  ⟨adj z.val, adelicEnvelopingAdjoint_mem_center hsmooth z.property⟩

private theorem word_empty : word ([] : List W) = 1 := rfl

private theorem word_cons (X : W) (w : List W) : word (X :: w) = word [X] * word w := by
  let := fun v : InfinitePlace F => InfinitePlaceGroupPoints.completionRCLike F v
  let := smoothChartedSpace F G hsmooth
  let := smoothLieGroup F G hsmooth
  let : LieGroup IG (minSmoothness ℝ 3) G∞ := LieGroup.of_le (n := ∞) (by simp)
  let X' := UniversalEnvelopingAlgebra.ι ℂ (L := ℂ ⊗[ℝ] LieG) ((1 : ℂ) ⊗ₜ[ℝ] (X : LieG))
  change X' * word w = (X' * 1) * word w
  rw [mul_one]

private theorem word_append (u v : List W) : word (u ++ v) = word u * word v := by
  induction u with
  | nil => rw [List.nil_append, word_empty, one_mul]
  | cons X u ih =>
    rw [List.cons_append, word_cons hsmooth X (u ++ v), word_cons hsmooth X u, ih, mul_assoc]

/-- The adjoint of an actual real differential word is its signed reverse. -/
theorem adelicEnvelopingAdjoint_word (u : List W) : adj (word u) = (-1 : ℂ) ^ u.length • word u.reverse := by
  let := fun v : InfinitePlace F => InfinitePlaceGroupPoints.completionRCLike F v
  let := smoothChartedSpace F G hsmooth
  let := smoothLieGroup F G hsmooth
  let : LieGroup IG (minSmoothness ℝ 3) G∞ := LieGroup.of_le (n := ∞) (by simp)
  have ha (x y : U) : adj (x * y) = adj y * adj x := Algebra.complexifiedEnvelopingAdjoint_mul LieG x y
  have hOne : adj 1 = 1 := Algebra.complexifiedEnvelopingAdjoint_one LieG
  have hSingle (X : W) : adj (word [X]) = -word [X] := by
    let X' := UniversalEnvelopingAlgebra.ι ℂ (L := ℂ ⊗[ℝ] LieG) ((1 : ℂ) ⊗ₜ[ℝ] (X : LieG))
    change adj (X' * 1) = -(X' * 1)
    rw [mul_one]
    exact Algebra.complexifiedEnvelopingAdjoint_real LieG (X : LieG)
  induction u with
  | nil => simp only [word_empty, hOne, List.length_nil, pow_zero, List.reverse_nil, one_smul]
  | cons X u ih =>
    rw [word_cons hsmooth X u, ha, ih, hSingle, List.reverse_cons, word_append, List.length_cons, pow_succ,
      mul_neg, smul_mul_assoc, ← neg_smul, mul_neg, mul_one]

set_option maxHeartbeats 1400000 in
/-- The actual complex enveloping algebra is spanned by finite words of real directions. -/
theorem span_adelicDirectionalWordEnveloping : Submodule.span ℂ (range (word)) = ⊤ := by
  let := fun v : InfinitePlace F => InfinitePlaceGroupPoints.completionRCLike F v
  let := smoothChartedSpace F G hsmooth
  let := smoothLieGroup F G hsmooth
  let : LieGroup IG (minSmoothness ℝ 3) G∞ := LieGroup.of_le (n := ∞) (by simp)
  let B := Submodule.span ℂ (range (word))
  have hWord (w : List W) : word w ∈ B := Submodule.subset_span (mem_range_self w)
  have hOne : (1 : U) ∈ B := word_empty hsmooth ▸ hWord []
  have hMul : B * B ≤ B := by
    change Submodule.span ℂ (range word) * Submodule.span ℂ (range word) ≤ B
    rw [Submodule.span_mul_span]
    apply Submodule.span_le.mpr
    rintro _ ⟨_, ⟨u, rfl⟩, _, ⟨v, rfl⟩, rfl⟩
    change word u * word v ∈ B
    rw [← word_append]
    exact hWord _
  have hAll : ∀ x : U, x ∈ B := by
    intro x
    induction x using envInduction with
    | algebraMap c =>
      rw [Algebra.algebraMap_eq_smul_one]
      exact B.smul_mem c hOne
    | «ι» Z₀ =>
      induction Z₀ using TensorProduct.inductionOn with
      | tmul c X =>
        let gen := UniversalEnvelopingAlgebra.ι ℂ (L := ℂ ⊗[ℝ] LieG)
        have hgen : gen ((1 : ℂ) ⊗ₜ[ℝ] X) ∈ B := by
          have hw := hWord [X]
          change gen ((1 : ℂ) ⊗ₜ[ℝ] X) * 1 ∈ B at hw
          rwa [mul_one] at hw
        have h : gen (c ⊗ₜ[ℝ] X) = c • gen ((1 : ℂ) ⊗ₜ[ℝ] X) := by
          rw [← map_smul, TensorProduct.smul_tmul', smul_eq_mul, mul_one]
        rw [h]
        exact B.smul_mem c hgen
      | add x y hx hy =>
        rw [map_add]
        exact B.add_mem hx hy
    | mul x y hx hy => exact hMul (Submodule.mul_mem_mul hx hy)
    | add x y hx hy => exact B.add_mem hx hy
  exact eq_top_iff.mpr fun x _ => hAll x

/-- An actual enveloping operator has a finite complex expansion in real differential words. -/
theorem exists_adelicDirectionalWordExpansion (a : U) :
    ∃ c : List W →₀ ℂ, c.sum (fun w z => z • word w) = a := by
  apply Finsupp.mem_span_range_iff_exists_finsupp.mp
  rw [span_adelicDirectionalWordEnveloping]
  exact Submodule.mem_top

section IntegratedAdjoint

variable [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom]
  {N : ℕ} (rho : MatrixRepresentation G (Fin N))
  (hcalc : AdelicDifferentialCommutator F G hsmooth) (K : Subgroup (AdelicGroupPoints F G))

local notation "Q" => NormOneRationalQuotient F G
local notation "dG" => normOneRationalQuotientHaarMeasure F G
local notation "rep" => fun q : Q => (q.out : normOneSubgroup F G).val
local notation "τ" => fun q : Q => rationalLogHeight F G rho (normOneQuotientInclusion F G q)
local notation "Zₛ" => RestrictionSplitCentre.canonicalSubgroup F G
local notation "Forms" => FinitePlotSmoothRationalFunctions F G
local notation "Ev" => finitePlotSmoothEvaluation F G
local notation "Act" => adelicEnvelopingAction F G hsmooth hcalc
local notation "isForm" => IsAutomorphicFunctionOn F G hsmooth hcalc (rationalSubgroup F G)
  (K.comap (ofInfinite F G).toMonoidHom) rho

local instance : AddCommGroup Forms := Module.addCommMonoidToAddCommGroup ℂ

/-- The actual enveloping action satisfies the Hermitian norm-one adjoint identity between
forms of the same unitary split-central character, with all differentiated pairings integrable. -/
def NormOneEnvelopingAdjointStatement : Prop :=
  IsConnectedReductive G → IsMaximalCompactSubgroup F G K → IsClosedSubgroup rho →
  ∀ f g : Forms, isForm (Ev f) → isForm (Ev g) → HasUniformSiegelTemperedBound rho (fun _ : Unit => Ev f) →
    ∀ ξ : Zₛ → ℂ, (∀ z, ‖ξ z‖ = 1) →
    (∀ z : Zₛ, ∀ x : A, Ev f (z.val * x) = ξ z * Ev f x) →
    (∀ z : Zₛ, ∀ x : A, Ev g (z.val * x) = ξ z * Ev g x) →
    (∀ m : ℕ, MemLp (fun q => normOneRationalRestriction (Ev g) q * ((τ q : ℝ) : ℂ) ^ m) 2 dG) →
    let P (a b : U) (q : Q) := Ev (Act a f) (rep q) * starRingEnd ℂ (Ev (Act b g) (rep q))
    (∀ a b, Integrable (P a b) dG) ∧
    ∀ a, (∫ q, P a 1 q ∂dG) = ∫ q, P 1 (adj a) q ∂dG

set_option maxHeartbeats 3000000 in
theorem normOneEnvelopingAdjoint : NormOneEnvelopingAdjointStatement hsmooth rho hcalc K := by
  intro hG hK hρ f g hf hg hTemp ξ hξ hFC hGC hMoments P
  have hWords := normOneAmbientWordAdjoint hsmooth rho hcalc K hG hK hρ (Ev f) (Ev g)
    hf hg hTemp ξ hξ hFC hGC hMoments
  let D (s t : List W) (q : Q) := adelicIteratedDirectionalValue hsmooth s (Ev f) (rep q) *
    starRingEnd ℂ (adelicIteratedDirectionalValue hsmooth t (Ev g) (rep q))
  have hPword (s t : List W) : P (word s) (word t) = D s t := by
    funext q
    change evaluate F G (Act (word s) f).val (rep q) * starRingEnd ℂ (evaluate F G (Act (word t) g).val (rep q)) = _
    rw [evaluate_adelicDirectionalWordEnveloping, evaluate_adelicDirectionalWordEnveloping]
    rfl
  have hAddL (a b c : U) : P (a + b) c = fun q => P a c q + P b c q := by
    funext q
    simp only [P, map_add, LinearMap.add_apply, Pi.add_apply, add_mul]
  have hAddR (a b c : U) : P a (b + c) = fun q => P a b q + P a c q := by
    funext q
    simp only [P, map_add, LinearMap.add_apply, Pi.add_apply, mul_add]
  have hSmulL (c : ℂ) (a b : U) : P (c • a) b = fun q => c * P a b q := by
    funext q
    simp only [P, map_smul, LinearMap.smul_apply, Pi.smul_apply, smul_eq_mul, mul_assoc]
  have hSmulR (c : ℂ) (a b : U) : P a (c • b) = fun q => starRingEnd ℂ c * P a b q := by
    funext q
    simp only [P, map_smul, LinearMap.smul_apply, Pi.smul_apply, smul_eq_mul, map_mul]
    ring
  have hZeroL (b : U) : P 0 b = 0 := by
    funext q
    simp only [P, map_zero, LinearMap.zero_apply, Pi.zero_apply, zero_mul]
  have hZeroR (a : U) : P a 0 = 0 := by
    funext q
    simp only [P, map_zero, LinearMap.zero_apply, Pi.zero_apply, mul_zero]
  have hSpan (a : U) : a ∈ Submodule.span ℂ (range word) := by
    rw [span_adelicDirectionalWordEnveloping]
    exact Submodule.mem_top
  have hWordInt (s : List W) (b : U) : Integrable (P (word s) b) dG := by
    induction hSpan b using Submodule.span_induction with
    | mem _ ht =>
      obtain ⟨t, rfl⟩ := ht
      rw [hPword]
      exact hWords.1 s t
    | zero => rw [hZeroR]; exact integrable_zero _ _ _
    | add a b _ _ ha hb => rw [hAddR]; exact ha.add hb
    | smul c b _ hb => rw [hSmulR]; exact hb.const_mul _
  have hInt (a b : U) : Integrable (P a b) dG := by
    induction hSpan a using Submodule.span_induction with
    | mem _ hs =>
      obtain ⟨s, rfl⟩ := hs
      exact hWordInt s b
    | zero => rw [hZeroL]; exact integrable_zero _ _ _
    | add a b _ _ ha hb => rw [hAddL]; exact ha.add hb
    | smul c a _ ha => rw [hSmulL]; exact ha.const_mul _
  refine ⟨hInt, fun a => ?_⟩
  induction hSpan a using Submodule.span_induction with
  | mem _ hs =>
    obtain ⟨s, rfl⟩ := hs
    rw [adelicEnvelopingAdjoint_word, hSmulR, integral_const_mul, ← word_empty hsmooth, hPword, hPword,
      map_pow, map_neg, map_one]
    simpa only [List.append_nil, List.nil_append] using hWords.2 s [] []
  | zero => simp only [map_zero, hZeroL, hZeroR]
  | add a b _ _ ha hb =>
    rw [map_add, hAddL, hAddR, integral_add (hInt a 1) (hInt b 1),
      integral_add (hInt 1 (adj a)) (hInt 1 (adj b)), ha, hb]
  | smul c a _ ha =>
    rw [map_smulₛₗ, hSmulL, hSmulR, integral_const_mul, integral_const_mul, ha]
    simp only [starRingEnd_apply, star_star]

end IntegratedAdjoint

end Langlands.Global
