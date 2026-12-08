import Langlands.Representation.NormalizedIntertwining.Archimedean.TemperedStrictTransfer
import Langlands.Representation.NormalizedIntertwining.Archimedean.LeviLanding
import Langlands.Representation.NormalizedIntertwining.Archimedean.RefinedIntertwiningInputs
import Langlands.Representation.NormalizedIntertwining.Archimedean.CrossIdentity
import Langlands.Representation.NormalizedIntertwining.Archimedean.NormalizePresentation
import Langlands.Representation.NormalizedIntertwining.RefinementInversions
import Langlands.Automorphic.AssociatedGammaCuspidalEquation

/-!
# Refining the blocks of an archimedean normalized operator: the reduction

Derives `RefinedIntertwiningAtPointStatement` (Mœglin–Waldspurger 1989, §I.11, p. 641) from
`ProductParameterStatement` and `RefinedPullbackStatement`, with the identity theorem
`MeromorphicFamily.cross_eq_of_eqOn_open`. See the paired Markdown.
-/

noncomputable section

namespace Langlands.NormalizedIntertwining.Archimedean

open Langlands.GeneralLinear Langlands.Geometric Langlands.Archimedean
  Langlands.HarmonicAnalysis

attribute [local instance 100] LieRing.ofAssociativeRing

variable {F : Type} [RCLike F] [MeasurableSpace F]

/-! ### Elementary facts on presentations -/

section Elementary

/-- For nonzero `a`, `b`: `a⁻¹ • x = b⁻¹ • y` exactly when `a • y = b • x`. -/
theorem inv_smul_eq_inv_smul_iff {M : Type*} [AddCommMonoid M] [Module ℂ M] {a b : ℂ}
    (ha : a ≠ 0) (hb : b ≠ 0) {x y : M} : a⁻¹ • x = b⁻¹ • y ↔ a • y = b • x := by
  constructor
  · intro h
    have h' := congrArg (fun z => (a * b) • z) h
    simp only [smul_smul] at h'
    rw [show a * b * a⁻¹ = b by field_simp, show a * b * b⁻¹ = a by field_simp] at h'
    exact h'.symm
  · intro h
    have h' := congrArg (fun z => (a⁻¹ * b⁻¹) • z) h
    simp only [smul_smul] at h'
    rw [show a⁻¹ * b⁻¹ * a = b⁻¹ by field_simp, show a⁻¹ * b⁻¹ * b = a⁻¹ by field_simp] at h'
    exact h'.symm

variable {N : ℕ} {B : BlockShape N}

/-- Two maps that are both the standard intertwining integral at `s` are equal. -/
theorem isIntertwiningIntegral_unique {μ : AdditiveHaarMeasure F}
    {σ : Equiv.Perm (Fin B.length)} {π : Blocks F B} {s : Fin B.length → ℂ}
    {A A' : InducedMap π s (permutedBlocks σ π) (permutedParameter σ s)}
    (hA : IsIntertwiningIntegral μ σ π s A) (hA' : IsIntertwiningIntegral μ σ π s A') :
    A = A' := by
  apply Subtype.ext
  apply LinearMap.ext
  intro f
  apply Subtype.ext
  funext g
  exact (hA f g).2.symm.trans (hA' f g).2

end Elementary

/-! ### Uniqueness of normalized values -/

section Uniqueness

variable (S : ParameterSystem F)

/-- The normalizing numerator depends on the Langlands parameters only up to reordering, when
the pair `L`-factors do. -/
theorem normalizingNumerator_congr_perm
    (hL1 : ∀ xs xs' ys ys' : List S.Param, xs.Perm xs' → ys.Perm ys' →
      S.pairL xs ys = S.pairL xs' ys')
    {m : ℕ} (σ : Equiv.Perm (Fin m)) {ds es : Fin m → List S.Param}
    (h : ∀ i, (ds i).Perm (es i)) :
    normalizingNumerator S σ ds = normalizingNumerator S σ es := by
  funext s
  refine Finset.prod_congr rfl fun ij _ => ?_
  rw [hL1 _ _ _ _ (h ij.1) ((h ij.2).map S.dual)]

/-- The normalizing denominator depends on the Langlands parameters only up to reordering,
when the pair `L`- and `ε`-factors do. -/
theorem normalizingDenominator_congr_perm
    (hL1 : ∀ xs xs' ys ys' : List S.Param, xs.Perm xs' → ys.Perm ys' →
      S.pairL xs ys = S.pairL xs' ys')
    (hE1 : ∀ xs xs' ys ys' : List S.Param, xs.Perm xs' → ys.Perm ys' →
      S.pairEpsilon xs ys = S.pairEpsilon xs' ys')
    {m : ℕ} (σ : Equiv.Perm (Fin m)) {ds es : Fin m → List S.Param}
    (h : ∀ i, (ds i).Perm (es i)) (a : Fˣ) :
    normalizingDenominator S σ ds a = normalizingDenominator S σ es a := by
  funext s
  refine Finset.prod_congr rfl fun ij _ => ?_
  rw [hL1 _ _ _ _ (h ij.1) ((h ij.2).map S.dual), hE1 _ _ _ _ (h ij.1) ((h ij.2).map S.dual)]

variable {N : ℕ} {B : BlockShape N}

/-- Two presentations of `N(σ, π, ·)` agree after clearing denominators, given Langlands
parameters of the blocks unique up to reordering, pair factors
that depend on the parameters only up to reordering, and pair `L`-factors without poles far
to the right. -/
theorem normalizedPresentation_cross_eq
    (hL1 : ∀ xs xs' ys ys' : List S.Param, xs.Perm xs' → ys.Perm ys' →
      S.pairL xs ys = S.pairL xs' ys')
    (hE1 : ∀ xs xs' ys ys' : List S.Param, xs.Perm xs' → ys.Perm ys' →
      S.pairEpsilon xs ys = S.pairEpsilon xs' ys')
    (hL4 : ∀ xs ys : List S.Param, ∃ R : ℝ, ∀ z : ℂ, R < z.re →
      (S.pairL xs ys).denominator z ≠ 0)
    {a : Fˣ} {σ : Equiv.Perm (Fin B.length)} {π : Blocks F B}
    (hU : ∀ i (es es' : List S.Param), S.IsParameter (π i) es → S.IsParameter (π i) es' →
      es.Perm es')
    {P Q : MeromorphicFamily π (permutedBlocks σ π) id (permutedParameter σ)}
    (hP : IsNormalizedPresentation S a σ π P) (hQ : IsNormalizedPresentation S a σ π Q) :
    ∀ s, P.den s • Q.num s = Q.den s • P.num s := by
  obtain ⟨ds, P₀, hds, hP₀, hPrel⟩ := hP
  obtain ⟨es, Q₀, hes, hQ₀, hQrel⟩ := hQ
  have hperm : ∀ i, (es i).Perm (ds i) := fun i => hU i _ _ (hes i) (hds i)
  rw [normalizingNumerator_congr_perm S hL1 σ hperm,
    normalizingDenominator_congr_perm S hL1 hE1 σ hperm] at hQrel
  have h0 := unnormalizedPresentations_cleared_eq hQ₀ hP₀
  set n := normalizingNumerator S σ ds with hn
  set d := normalizingDenominator S σ ds a with hd
  let h : (Fin B.length → ℂ) → ℂ := fun s => n s * P₀.den s * Q₀.den s
  have key : ∀ s, h s • (P.den s • Q.num s) = h s • (Q.den s • P.num s) := by
    intro s
    calc h s • (P.den s • Q.num s)
        = (P.den s * P₀.den s) • ((n s * Q₀.den s) • Q.num s) := by
          simp only [h, smul_smul]; congr 1; ring
      _ = (P.den s * P₀.den s) • ((Q.den s * d s) • Q₀.num s) := by rw [hQrel s]
      _ = (P.den s * Q.den s * d s) • (P₀.den s • Q₀.num s) := by
          rw [smul_smul, smul_smul]; congr 1; ring
      _ = (P.den s * Q.den s * d s) • (Q₀.den s • P₀.num s) := by rw [h0 s]
      _ = (Q.den s * Q₀.den s) • ((P.den s * d s) • P₀.num s) := by
          rw [smul_smul, smul_smul]; congr 1; ring
      _ = (Q.den s * Q₀.den s) • ((n s * P₀.den s) • P.num s) := by rw [← hPrel s]
      _ = h s • (Q.den s • P.num s) := by
          simp only [h, smul_smul]; congr 1; ring
  have hcont : Continuous h :=
    (((normalizingNumerator_differentiable (S := S) σ ds).mul P₀.den_differentiable).mul
      Q₀.den_differentiable).continuous
  refine MeromorphicFamily.cross_eq_of_eqOn_open (U := {s | h s ≠ 0}) P Q
    (isOpen_ne_fun hcont continuous_const) ?_ ?_
  · obtain ⟨c₀, hc₀⟩ := hP₀
    obtain ⟨c₁, hc₁⟩ := hQ₀
    choose R hR using fun ij : Fin B.length × Fin B.length =>
      hL4 (ds ij.1) ((ds ij.2).map S.dual)
    let c := max (max c₀ c₁) (∑ ij, |R ij|)
    obtain ⟨s, hs⟩ := inversionCone_nonempty σ c
    refine ⟨s, ?_⟩
    have hs₀ : ∀ ij ∈ permutationInversions B.length σ, c₀ < (s ij.1 - s ij.2).re :=
      fun ij hij => lt_of_le_of_lt ((le_max_left _ _).trans (le_max_left _ _)) (hs ij hij)
    have hs₁ : ∀ ij ∈ permutationInversions B.length σ, c₁ < (s ij.1 - s ij.2).re :=
      fun ij hij => lt_of_le_of_lt ((le_max_right _ _).trans (le_max_left _ _)) (hs ij hij)
    have hn0 : n s ≠ 0 := by
      rw [hn]
      unfold normalizingNumerator
      refine Finset.prod_ne_zero_iff.mpr fun ij hij => hR ij _ ?_
      have h1 : R ij ≤ ∑ ij, |R ij| :=
        (le_abs_self _).trans (Finset.single_le_sum (f := fun ij => |R ij|)
          (fun _ _ => abs_nonneg _) (Finset.mem_univ ij))
      have h2 := hs ij hij
      have h3 : ∑ ij, |R ij| ≤ c := le_max_right _ _
      simp only [Complex.sub_re, Complex.add_re, Complex.one_re] at h2 ⊢
      linarith
    exact mul_ne_zero (mul_ne_zero hn0 (hc₀ s hs₀).1) (hc₁ s hs₁).1
  · intro s hs
    exact smul_right_injective _ hs (key s)

end Uniqueness

/-! ### Normalizing factors of refined blocks -/

section Factors

/-- A product over the inversions of `refinedPermutation B C σ` is the product over the
inversions `(i, j)` of `σ` and over all pairs of a refined block of `π_i` and one of `π_j`. -/
theorem prod_refinedPermutationInversions {M : Type*} [CommMonoid M] {N : ℕ}
    (B : BlockShape N) (C : BlockRefinement B) (σ : Equiv.Perm (Fin B.length))
    (f : Fin (B.flatten C).length × Fin (B.flatten C).length → M) :
    ∏ kl ∈ permutationInversions (B.flatten C).length (refinedPermutation B C σ), f kl =
      ∏ ij ∈ permutationInversions B.length σ, ∏ a : Fin (C ij.1).length,
        ∏ b : Fin (C ij.2).length,
          f (B.flattenBlockEquiv C ⟨ij.1, a⟩, B.flattenBlockEquiv C ⟨ij.2, b⟩) := by
  rw [← Finset.prod_coe_sort
      (permutationInversions (B.flatten C).length (refinedPermutation B C σ)),
    ← Finset.prod_coe_sort (permutationInversions B.length σ)]
  refine (Fintype.prod_equiv (refinedInversionEquiv B C σ)
    (fun x => f (refinedInversionEquiv B C σ x).1) (fun kl => f kl.1)
    fun _ => rfl).symm.trans ?_
  rw [Fintype.prod_sigma]
  refine Finset.prod_congr rfl fun ij _ => ?_
  rw [Fintype.prod_prod_type]
  rfl

variable {α : Type*}

/-- A list product of finite products is the finite product of the list products. -/
theorem list_prod_map_finsetProd {M : Type*} [CommMonoid M] {ι : Type*} [Fintype ι]
    (l : List α) (g : α → ι → M) :
    (l.map fun x => ∏ i, g x i).prod = ∏ i, (l.map fun x => g x i).prod := by
  induction l with
  | nil => simp
  | cons x l ih => simp [ih, Finset.prod_mul_distrib]

/-- The product of `g` over the concatenation of the lists `X a` is the product over `a` of
the products over `X a`. -/
theorem list_prod_map_flatten_ofFn {M : Type*} [CommMonoid M] {p : ℕ} (X : Fin p → List α)
    (g : α → M) : (((List.ofFn X).flatten).map g).prod = ∏ a, ((X a).map g).prod := by
  simp [List.map_flatten, List.prod_flatten, List.map_ofFn, List.prod_ofFn, Function.comp_def]

/-- The product `∏_{x ∈ xs} ∏_{y ∈ ys} ℓ x y z` of a kernel `ℓ` over two lists. -/
def pairKernelProduct (ℓ : α → α → ℂ → ℂ) (xs ys : List α) (z : ℂ) : ℂ :=
  (xs.map fun x => (ys.map fun y => ℓ x y z).prod).prod

theorem pairKernelProduct_perm (ℓ : α → α → ℂ → ℂ) {xs xs' ys ys' : List α}
    (hx : xs.Perm xs') (hy : ys.Perm ys') (z : ℂ) :
    pairKernelProduct ℓ xs ys z = pairKernelProduct ℓ xs' ys' z := by
  have h : ∀ x, (ys.map fun y => ℓ x y z).prod = (ys'.map fun y => ℓ x y z).prod :=
    fun x => (hy.map _).prod_eq
  simp only [pairKernelProduct, h]
  exact (hx.map _).prod_eq

theorem pairKernelProduct_flatten (ℓ : α → α → ℂ → ℂ) {p q : ℕ} (X : Fin p → List α)
    (Y : Fin q → List α) (z : ℂ) :
    pairKernelProduct ℓ (List.ofFn X).flatten (List.ofFn Y).flatten z =
      ∏ a, ∏ b, pairKernelProduct ℓ (X a) (Y b) z := by
  simp only [pairKernelProduct, list_prod_map_flatten_ofFn, list_prod_map_finsetProd]

theorem pairKernelProduct_map (ℓ : α → α → ℂ → ℂ) (f g : α → α) (h : ℂ → ℂ)
    (hfg : ∀ x y z, ℓ (f x) (g y) z = ℓ x y (h z)) (xs ys : List α) (z : ℂ) :
    pairKernelProduct ℓ (xs.map f) (ys.map g) z = pairKernelProduct ℓ xs ys (h z) := by
  simp [pairKernelProduct, List.map_map, Function.comp_def, hfg]

variable (S : ParameterSystem F)

/-- The pair `L`-denominators over the inversions of the refined permutation, at the refined
parameter, are those over the inversions of `σ`, when the parameter of `π_i` is a reordering
of the twisted parameters of its refined blocks and the pair `L`-denominators are products of
a kernel `ℓ` shifting with the twists. -/
theorem refined_pairDenominator_prod {tw : ℝ → S.Param → S.Param} (ℓ : S.Param → S.Param → ℂ → ℂ)
    (hK : ∀ xs ys z, (S.pairL xs (ys.map S.dual)).denominator z = pairKernelProduct ℓ xs ys z)
    (hKs : ∀ x y (u u' : ℝ) z, ℓ (tw u x) (tw u' y) z = ℓ x y (z + (u : ℂ) - u'))
    {N : ℕ} {B : BlockShape N} (C : BlockRefinement B) (σ : Equiv.Perm (Fin B.length))
    (v : ∀ i, Fin (C i).length → ℝ) (dsD : Fin (B.flatten C).length → List S.Param)
    (ds : Fin B.length → List S.Param)
    (hds : ∀ i, (ds i).Perm
      (List.ofFn fun a => (dsD (B.flattenBlockEquiv C ⟨i, a⟩)).map (tw (v i a))).flatten)
    (w : ℂ) (s : Fin B.length → ℂ) :
    ∏ kl ∈ permutationInversions (B.flatten C).length (refinedPermutation B C σ),
        (S.pairL (dsD kl.1) ((dsD kl.2).map S.dual)).denominator
          (w + refinedParameter B C v s kl.1 - refinedParameter B C v s kl.2) =
      ∏ ij ∈ permutationInversions B.length σ,
        (S.pairL (ds ij.1) ((ds ij.2).map S.dual)).denominator (w + s ij.1 - s ij.2) := by
  rw [prod_refinedPermutationInversions]
  refine Finset.prod_congr rfl fun ij _ => ?_
  rw [hK, pairKernelProduct_perm ℓ (hds ij.1) (hds ij.2), pairKernelProduct_flatten]
  refine Finset.prod_congr rfl fun a _ => Finset.prod_congr rfl fun b _ => ?_
  rw [hK, pairKernelProduct_map ℓ _ _ (fun z => z + (v ij.1 a : ℂ) - v ij.2 b)
    (fun x y z => hKs x y _ _ z)]
  simp only [refinedParameter]
  rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply]
  congr 1
  ring

/-- The numerator of the normalizing factor of the refined blocks at the refined parameter is
that of the coarse blocks. -/
theorem normalizingNumerator_refined {tw : ℝ → S.Param → S.Param}
    (ℓ : S.Param → S.Param → ℂ → ℂ)
    (hK : ∀ xs ys z, (S.pairL xs (ys.map S.dual)).denominator z = pairKernelProduct ℓ xs ys z)
    (hKs : ∀ x y (u u' : ℝ) z, ℓ (tw u x) (tw u' y) z = ℓ x y (z + (u : ℂ) - u'))
    {N : ℕ} {B : BlockShape N} (C : BlockRefinement B) (σ : Equiv.Perm (Fin B.length))
    (v : ∀ i, Fin (C i).length → ℝ) (dsD : Fin (B.flatten C).length → List S.Param)
    (ds : Fin B.length → List S.Param)
    (hds : ∀ i, (ds i).Perm
      (List.ofFn fun a => (dsD (B.flattenBlockEquiv C ⟨i, a⟩)).map (tw (v i a))).flatten)
    (s : Fin B.length → ℂ) :
    normalizingNumerator S (refinedPermutation B C σ) dsD (refinedParameter B C v s) =
      normalizingNumerator S σ ds s :=
  refined_pairDenominator_prod S ℓ hK hKs C σ v dsD ds hds 1 s

/-- The product of the pair `ε`-factors in `normalizingDenominator`. -/
def epsilonPart {m : ℕ} (σ : Equiv.Perm (Fin m)) (ds : Fin m → List S.Param) (a : Fˣ)
    (s : Fin m → ℂ) : ℂ :=
  ∏ ij ∈ permutationInversions m σ,
    (S.pairEpsilon (ds ij.1) ((ds ij.2).map S.dual) a (s ij.1 - s ij.2) : ℂ)

/-- The product of the pair `L`-denominators in `normalizingDenominator`. -/
def lDenominatorPart {m : ℕ} (σ : Equiv.Perm (Fin m)) (ds : Fin m → List S.Param)
    (s : Fin m → ℂ) : ℂ :=
  ∏ ij ∈ permutationInversions m σ,
    (S.pairL (ds ij.1) ((ds ij.2).map S.dual)).denominator (s ij.1 - s ij.2)

theorem normalizingDenominator_eq_mul {m : ℕ} (σ : Equiv.Perm (Fin m))
    (ds : Fin m → List S.Param) (a : Fˣ) (s : Fin m → ℂ) :
    normalizingDenominator S σ ds a s = lDenominatorPart S σ ds s * epsilonPart S σ ds a s :=
  Finset.prod_mul_distrib

theorem epsilonPart_ne_zero {m : ℕ} (σ : Equiv.Perm (Fin m)) (ds : Fin m → List S.Param)
    (a : Fˣ) (s : Fin m → ℂ) : epsilonPart S σ ds a s ≠ 0 :=
  Finset.prod_ne_zero_iff.mpr fun _ _ => Units.ne_zero _

private theorem differentiable_finsetProd {m : ℕ} {ι : Type} [DecidableEq ι]
    (I : Finset ι) {f : ι → (Fin m → ℂ) → ℂ} (hf : ∀ i ∈ I, Differentiable ℂ (f i)) :
    Differentiable ℂ (fun t => ∏ i ∈ I, f i t) := by
  intro t
  exact (HasFDerivAt.finsetProd (g' := fun i => fderiv ℂ (f i) t)
    fun i hi => (hf i hi t).hasFDerivAt).differentiableAt

theorem epsilonPart_differentiable {m : ℕ} (σ : Equiv.Perm (Fin m))
    (ds : Fin m → List S.Param) (a : Fˣ)
    (hε : ∀ xs ys, Differentiable ℂ (fun z => (S.pairEpsilon xs ys a z : ℂ))) :
    Differentiable ℂ (epsilonPart S σ ds a) := by
  unfold epsilonPart
  refine differentiable_finsetProd _ fun ij _ => ?_
  exact (hε _ _).comp ((differentiable_apply ij.1).sub (differentiable_apply ij.2))

/-- The `L`-part of the denominator of the normalizing factor of the refined blocks at the
refined parameter is that of the coarse blocks. -/
theorem lDenominatorPart_refined {tw : ℝ → S.Param → S.Param}
    (ℓ : S.Param → S.Param → ℂ → ℂ)
    (hK : ∀ xs ys z, (S.pairL xs (ys.map S.dual)).denominator z = pairKernelProduct ℓ xs ys z)
    (hKs : ∀ x y (u u' : ℝ) z, ℓ (tw u x) (tw u' y) z = ℓ x y (z + (u : ℂ) - u'))
    {N : ℕ} {B : BlockShape N} (C : BlockRefinement B) (σ : Equiv.Perm (Fin B.length))
    (v : ∀ i, Fin (C i).length → ℝ) (dsD : Fin (B.flatten C).length → List S.Param)
    (ds : Fin B.length → List S.Param)
    (hds : ∀ i, (ds i).Perm
      (List.ofFn fun a => (dsD (B.flattenBlockEquiv C ⟨i, a⟩)).map (tw (v i a))).flatten)
    (s : Fin B.length → ℂ) :
    lDenominatorPart S (refinedPermutation B C σ) dsD (refinedParameter B C v s) =
      lDenominatorPart S σ ds s := by
  have h := refined_pairDenominator_prod S ℓ hK hKs C σ v dsD ds hds 0 s
  unfold lDenominatorPart
  simpa only [zero_add] using h

end Factors

/-! ### Pulling normalized presentations back -/

section Construction

variable {ι : Type} [Fintype ι] {N : ℕ} {B B' : BlockShape N} {π : Blocks F B}
  {π' : Blocks F B'} {θ : (ι → ℂ) → Fin B.length → ℂ} {θ' : (ι → ℂ) → Fin B'.length → ℂ}

/-- The family `t ↦ (E' t * den t)⁻¹ • E t • num t`: denominator multiplied by the entire
function `E'` without zeros, numerators by the entire function `E`. -/
def MeromorphicFamily.rescale (P : MeromorphicFamily π π' θ θ') (E E' : (ι → ℂ) → ℂ)
    (hE : Differentiable ℂ E) (hE' : Differentiable ℂ E') (hE'0 : ∀ t, E' t ≠ 0) :
    MeromorphicFamily π π' θ θ' where
  den t := E' t * P.den t
  den_differentiable := hE'.mul P.den_differentiable
  den_ne_zero := by
    obtain ⟨t, ht⟩ := P.den_ne_zero
    exact ⟨t, mul_ne_zero (hE'0 t) ht⟩
  chartNumerator t := E t • P.chartNumerator t
  chartNumerator_differentiable φ k m := by
    change Differentiable ℂ (fun t => E t * P.chartNumerator t φ k m)
    exact hE.mul (P.chartNumerator_differentiable φ k m)
  num t := E t • P.num t
  chart t f := by
    change compactRestriction ((E t • (P.num t).1) f) =
      E t • P.chartNumerator t (compactRestriction f)
    rw [LinearMap.smul_apply, map_smul, P.chart]

variable (S : ParameterSystem F)

/-- Pulling a normalized presentation of `N(τ, D, ·)` regular at `t s₀` back along induction
in stages gives a normalized presentation of `N(σ, π, ·)` regular at `s₀`, whose value at
`s₀` corresponds under `T₁ s₀`, `T₂ s₀` to a nonzero multiple of that of `N(τ, D, ·)`. -/
theorem exists_pulledBack_normalized {tw : ℝ → S.Param → S.Param}
    (ℓ : S.Param → S.Param → ℂ → ℂ)
    (hK : ∀ xs ys z, (S.pairL xs (ys.map S.dual)).denominator z = pairKernelProduct ℓ xs ys z)
    (hKs : ∀ x y (u u' : ℝ) z, ℓ (tw u x) (tw u' y) z = ℓ x y (z + (u : ℂ) - u'))
    {a : Fˣ} (hε : ∀ xs ys, Differentiable ℂ (fun z => (S.pairEpsilon xs ys a z : ℂ)))
    {B : BlockShape N} {π : Blocks F B} {C : BlockRefinement B}
    {D : Blocks F (B.flatten C)} {v : ∀ i, Fin (C i).length → ℝ}
    {σ : Equiv.Perm (Fin B.length)} {ds : Fin B.length → List S.Param}
    (hds : IsBlockParameters S π ds)
    (hperm : ∀ dsD, IsBlockParameters S D dsD → ∀ i, (ds i).Perm
      (List.ofFn fun k => (dsD (B.flattenBlockEquiv C ⟨i, k⟩)).map (tw (v i k))).flatten)
    (T₁ : ∀ s, InducedMap π s D (refinedParameter B C v s))
    (T₂ : ∀ s, InducedMap (permutedBlocks σ π) (permutedParameter σ s)
      (permutedBlocks (refinedPermutation B C σ) D)
      (permutedParameter (refinedPermutation B C σ) (refinedParameter B C v s)))
    (hT₂ : ∀ s, Function.Injective (T₂ s).1)
    (hpull : ∀ P' : MeromorphicFamily D (permutedBlocks (refinedPermutation B C σ) D) id
        (permutedParameter (refinedPermutation B C σ)),
      (∃ s, P'.den (refinedParameter B C v s) ≠ 0) →
      ∃ P : MeromorphicFamily π (permutedBlocks σ π) id (permutedParameter σ),
        (∀ s, P.den s = P'.den (refinedParameter B C v s)) ∧
        (∀ s f, (T₂ s).1 ((P.num s).1 f) =
          (P'.num (refinedParameter B C v s)).1 ((T₁ s).1 f)) ∧
        ∀ μ : AdditiveHaarMeasure F,
          IsUnnormalizedPresentation μ (refinedPermutation B C σ) D P' →
            IsUnnormalizedPresentation μ σ π P)
    {P' : MeromorphicFamily D (permutedBlocks (refinedPermutation B C σ) D) id
      (permutedParameter (refinedPermutation B C σ))}
    (hP' : IsNormalizedPresentation S a (refinedPermutation B C σ) D P')
    {s₀ : Fin B.length → ℂ} (hs₀ : P'.den (refinedParameter B C v s₀) ≠ 0) :
    ∃ Q : MeromorphicFamily π (permutedBlocks σ π) id (permutedParameter σ),
      IsNormalizedPresentation S a σ π Q ∧ Q.IsRegularAt s₀ ∧
        ∃ κ : ℂ, κ ≠ 0 ∧ ∀ f, (T₂ s₀).1 ((Q.value s₀).1 f) =
          κ • (P'.value (refinedParameter B C v s₀)).1 ((T₁ s₀).1 f) := by
  obtain ⟨dsD, P'₀, hdsD, hP'₀, hrel'⟩ := hP'
  have hds' := hperm dsD hdsD
  -- the unnormalized presentation is regular somewhere on the image of the refined parameter
  have hreg₀ : ∃ s, P'₀.den (refinedParameter B C v s) ≠ 0 := by
    obtain ⟨c, hc⟩ := hP'₀
    obtain ⟨c', hc'⟩ := exists_refinedChamber_bound B C σ v c
    obtain ⟨s, hs⟩ := inversionCone_nonempty σ c'
    exact ⟨s, (hc _ (hc' s hs)).1⟩
  obtain ⟨P, hPden, hPnum, -⟩ := hpull P' ⟨s₀, hs₀⟩
  obtain ⟨P₀, hP₀den, hP₀num, hP₀pres⟩ := hpull P'₀ hreg₀
  have hP₀ := hP₀pres _ hP'₀
  let τ := refinedPermutation B C σ
  let t := refinedParameter B C v
  let Eσ := epsilonPart S σ ds a
  let Eτ := fun s => epsilonPart S τ dsD a (t s)
  have hEσ : Differentiable ℂ Eσ := epsilonPart_differentiable S σ ds a hε
  have ht : Differentiable ℂ t := by
    intro s
    rw [differentiableAt_pi]
    intro k
    exact ((differentiable_apply _).add_const _) s
  have hEτ : Differentiable ℂ Eτ := (epsilonPart_differentiable S τ dsD a hε).comp ht
  have hEτ0 : ∀ s, Eτ s ≠ 0 := fun s => epsilonPart_ne_zero S τ dsD a (t s)
  -- the relation pulled back along `T₁`, `T₂`
  have hrel : ∀ s, (normalizingNumerator S σ ds s * P₀.den s) • P.num s =
      (P.den s * (lDenominatorPart S σ ds s * Eτ s)) • P₀.num s := by
    intro s
    apply Subtype.ext
    apply LinearMap.ext
    intro f
    apply hT₂ s
    have h := congrArg (fun A : InducedMap D (t s) (permutedBlocks τ D)
      (permutedParameter τ (t s)) => A.1 ((T₁ s).1 f)) (hrel' (t s))
    simp only [Submodule.coe_smul, LinearMap.smul_apply] at h
    simp only [Submodule.coe_smul, LinearMap.smul_apply, map_smul, hPnum, hP₀num]
    rw [normalizingNumerator_refined S ℓ hK hKs C σ v dsD ds hds' s,
      normalizingDenominator_eq_mul, lDenominatorPart_refined S ℓ hK hKs C σ v dsD ds hds' s,
      ← hP₀den, ← hPden] at h
    exact h
  let Q := P.rescale Eσ Eτ hEσ hEτ hEτ0
  have hQ : IsNormalizedPresentation S a σ π Q := by
    refine ⟨ds, P₀, hds, hP₀, fun s => ?_⟩
    change (normalizingNumerator S σ ds s * P₀.den s) • (Eσ s • P.num s) =
      ((Eτ s * P.den s) * normalizingDenominator S σ ds a s) • P₀.num s
    rw [smul_comm, hrel s, smul_smul, normalizingDenominator_eq_mul]
    congr 1
    ring
  have hQreg : Q.IsRegularAt s₀ := by
    change Eτ s₀ * P.den s₀ ≠ 0
    rw [hPden]
    exact mul_ne_zero (hEτ0 s₀) hs₀
  refine ⟨Q, hQ, hQreg, Eσ s₀ / Eτ s₀,
    div_ne_zero (epsilonPart_ne_zero S σ ds a s₀) (hEτ0 s₀), fun f => ?_⟩
  change (T₂ s₀).1 ((((Eτ s₀ * P.den s₀)⁻¹ • (Eσ s₀ • P.num s₀)) :
      InducedMap π s₀ (permutedBlocks σ π) (permutedParameter σ s₀)).1 f) =
    (Eσ s₀ / Eτ s₀) • (((P'.den (t s₀))⁻¹ • P'.num (t s₀) :
      InducedMap D (t s₀) (permutedBlocks τ D) (permutedParameter τ (t s₀))).1 ((T₁ s₀).1 f))
  simp only [Submodule.coe_smul, LinearMap.smul_apply, map_smul, hPnum, smul_smul, hPden]
  congr 1
  rw [mul_inv]
  ring

end Construction

/-! ### The reduction -/

section Main

/-- A nonzero multiple of a bijective linear map is bijective. -/
theorem bijective_smul_linearMap {M M' : Type*} [AddCommGroup M] [Module ℂ M]
    [AddCommGroup M'] [Module ℂ M'] {κ : ℂ} (hκ : κ ≠ 0) {T : M →ₗ[ℂ] M'}
    (hT : Function.Bijective T) : Function.Bijective (κ • T) := by
  refine ⟨fun x y h => hT.1 (smul_right_injective M' hκ ?_), fun y => ?_⟩
  · simpa only [LinearMap.smul_apply] using h
  · obtain ⟨x, hx⟩ := hT.2 (κ⁻¹ • y)
    exact ⟨x, by rw [LinearMap.smul_apply, hx, smul_smul, mul_inv_cancel₀ hκ, one_smul]⟩

variable (S : ParameterSystem F)

/-- `RefinedIntertwiningAtPointFor F S` from the Langlands parameters of products for the twists `tw`, and the pullback along induction in stages, when
the pair `L`-denominators `L(z, xs × ys^∨)⁻¹` are the products `∏_{x ∈ xs, y ∈ ys} ℓ x y z`
of a kernel `ℓ` with `ℓ (tw u x) (tw u' y) z = ℓ x y (z + u - u')`, the pair `L`- and
`ε`-factors do not depend on the order of the blocks, the pair `L`-factors have no poles far
to the right, and the pair `ε`-factors are entire. -/
theorem refinedIntertwiningAtPointFor_of {tw : ℝ → S.Param → S.Param}
    (hB : ProductParameterFor F S tw)
    (hC : RefinedPullbackFor F) (ℓ : S.Param → S.Param → ℂ → ℂ)
    (hK : ∀ xs ys z, (S.pairL xs (ys.map S.dual)).denominator z = pairKernelProduct ℓ xs ys z)
    (hKs : ∀ x y (u u' : ℝ) z, ℓ (tw u x) (tw u' y) z = ℓ x y (z + (u : ℂ) - u'))
    (hL1 : ∀ xs xs' ys ys' : List S.Param, xs.Perm xs' → ys.Perm ys' →
      S.pairL xs ys = S.pairL xs' ys')
    (hE1 : ∀ xs xs' ys ys' : List S.Param, xs.Perm xs' → ys.Perm ys' →
      S.pairEpsilon xs ys = S.pairEpsilon xs' ys')
    (hL4 : ∀ xs ys : List S.Param, ∃ R : ℝ, ∀ z : ℂ, R < z.re →
      (S.pairL xs ys).denominator z ≠ 0)
    (hε : ∀ a xs ys, Differentiable ℂ (fun z => (S.pairEpsilon xs ys a z : ℂ))) :
    RefinedIntertwiningAtPointFor F S := by
  intro c N B π C δ v hπ hδ hpres σ s₀ e D t τ hhol
  obtain ⟨T₁, T₂, hT₁, hT₂, hpull⟩ := hC N B π C δ v hπ hδ hpres σ
  obtain ⟨P'n, hP'n, hreg⟩ := hhol
  obtain ⟨dsD₀, -, hdsD₀, -, -⟩ := id hP'n
  -- parameters of the refined blocks from parameters of the flattened blocks
  have hδpar : ∀ dsD : Fin (B.flatten C).length → List S.Param,
      (∀ j, S.IsParameter (δ (e.symm j).1 (e.symm j).2) (dsD j)) →
      ∀ i k, S.IsParameter (δ i k) (dsD (e ⟨i, k⟩)) := by
    intro dsD h i k
    have h' := h (e ⟨i, k⟩)
    rw [Equiv.symm_apply_apply] at h'
    exact h'
  have hBi : ∀ i (dsδ : Fin (C i).length → List S.Param),
      (∀ k, S.IsParameter (δ i k) (dsδ k)) →
      (∃ es, S.IsParameter (π i) es) ∧ ∀ es, S.IsParameter (π i) es →
        es.Perm (List.ofFn fun k => (dsδ k).map (tw (v i k))).flatten :=
    fun i => hB _ (π i) (C i) (δ i) (v i) (hπ i) (hδ i) (hpres i)
  choose ds hds using fun i => (hBi i _ (hδpar dsD₀ hdsD₀ i)).1
  have hperm : ∀ dsD : Fin (B.flatten C).length → List S.Param,
      IsBlockParameters S D dsD → ∀ i, (ds i).Perm
        (List.ofFn fun k => (dsD (B.flattenBlockEquiv C ⟨i, k⟩)).map (tw (v i k))).flatten :=
    fun dsD h i => (hBi i _ (hδpar dsD h i)).2 _ (hds i)
  have hU : ∀ i (es es' : List S.Param), S.IsParameter (π i) es →
      S.IsParameter (π i) es' → es.Perm es' := fun i es es' h h' =>
    ((hBi i _ (hδpar dsD₀ hdsD₀ i)).2 es h).trans ((hBi i _ (hδpar dsD₀ hdsD₀ i)).2 es' h').symm
  have hT₂inj : ∀ s, Function.Injective (T₂ s).1 := fun s => (hT₂ s).1
  obtain ⟨Q, hQ, hQreg, -⟩ := exists_pulledBack_normalized S ℓ hK hKs (hε c) hds hperm T₁ T₂
    hT₂inj hpull hP'n hreg
  refine ⟨⟨Q, hQ, hQreg⟩, ?_⟩
  rintro A A' ⟨Q₁, hQ₁, hQ₁reg, rfl⟩ ⟨P'₁, hP'₁, hP'₁reg, rfl⟩
  obtain ⟨Q₂, hQ₂, hQ₂reg, κ, hκ, hrel⟩ := exists_pulledBack_normalized S ℓ hK hKs (hε c) hds
    hperm T₁ T₂ hT₂inj hpull hP'₁ hP'₁reg
  have hval : Q₁.value s₀ = Q₂.value s₀ :=
    (inv_smul_eq_inv_smul_iff hQ₁reg hQ₂reg).mpr
      (normalizedPresentation_cross_eq S hL1 hE1 hL4 hU hQ₁ hQ₂ s₀)
  refine ⟨(T₁ s₀).1, κ⁻¹ • (T₂ s₀).1, (T₁ s₀).2, hT₁ s₀, Submodule.smul_mem _ _ (T₂ s₀).2,
    bijective_smul_linearMap (inv_ne_zero hκ) (hT₂ s₀), fun f => ?_⟩
  rw [LinearMap.smul_apply, hval, hrel f, smul_smul, inv_mul_cancel₀ hκ, one_smul]

/-! ### The real and complex pair factors -/

section Instances

open Langlands.LocalFactor Langlands.LocalFactor.Archimedean
  Langlands.Global.RankinSelbergGlobal.RealLocalJacquet

/-- The product of a concatenation of lists is the product of their products. -/
theorem list_prod_flatMap {β M : Type*} [CommMonoid M] (l : List β) (f : β → List M) :
    (l.flatMap f).prod = (l.map fun x => (f x).prod).prod := by
  induction l with
  | nil => simp
  | cons x l ih => simp [List.flatMap_cons, List.prod_append, ih]

/-- The real pair kernel: the `L`-denominator of the tensor product `x ⊗ y^∨` of two real
blocks at `z`. -/
def realPairKernel (x y : RealBlock) (z : ℂ) : ℂ :=
  ((x.tensor (dualBlock y)).map fun b => b.lFactor.denominator z).prod

theorem realPairLFactor_denominator_eq_kernel (xs ys : List RealBlock) (z : ℂ) :
    (realPairLFactor xs (ys.map dualBlock)).denominator z =
      pairKernelProduct realPairKernel xs ys z := by
  simp [realPairLFactor, realPairBlocks, denominator_realLFactor, pairKernelProduct,
    realPairKernel, List.map_flatMap, list_prod_flatMap, List.flatMap_map]

theorem realPairKernel_twist (x y : RealBlock) (u u' : ℝ) (z : ℂ) :
    realPairKernel (realBlockTwist u x) (realBlockTwist u' y) z =
      realPairKernel x y (z + (u : ℂ) - u') := by
  cases x <;> cases y <;>
    simp only [realPairKernel, realBlockTwist, RealLeviSlices.twistBlock, dualBlock,
      RealBlock.tensor, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil,
      RealBlock.lFactor, RealCharacterData.lFactor, ComplexCharacterData.realInducedLFactor,
      ComplexCharacterData.lFactor, realTateL, complexTateL, ReciprocalEntire.denominator_shift,
      RealCharacterData.mul, ComplexCharacterData.twistReal, ComplexCharacterData.mul,
      ComplexCharacterData.conj, RealCharacterData.inverse, ComplexCharacterData.inverse,
      RealJacquetFrobenius.charData, characterOfParams] <;>
    ring_nf

/-- The complex pair kernel: the `L`-denominator of the character `x y^{-1}` at `z`. -/
def complexPairKernel (x y : ComplexCharacterData) (z : ℂ) : ℂ :=
  (x.mul y.inverse).lFactor.denominator z

theorem complexPairLFactor_denominator_eq_kernel (xs ys : List ComplexCharacterData) (z : ℂ) :
    (complexPairLFactor xs (ys.map ComplexCharacterData.inverse)).denominator z =
      pairKernelProduct complexPairKernel xs ys z := by
  simp [complexPairLFactor, complexPairBlocks, denominator_complexLFactor, pairKernelProduct,
    complexPairKernel, List.map_flatMap, list_prod_flatMap, List.map_map, Function.comp_def]

theorem complexPairKernel_twist (x y : ComplexCharacterData) (u u' : ℝ) (z : ℂ) :
    complexPairKernel (complexCharacterTwist u x) (complexCharacterTwist u' y) z =
      complexPairKernel x y (z + (u : ℂ) - u') := by
  simp only [complexPairKernel, complexCharacterTwist, ComplexCharacterData.lFactor,
    complexTateL, ReciprocalEntire.denominator_shift, ComplexCharacterData.mul,
    ComplexCharacterData.inverse, characterOfParams]
  ring_nf

end Instances

/-- `RefinedIntertwiningAtPointStatement` (Mœglin–Waldspurger 1989, §I.11, p. 641) from the
Langlands parameters of irreducible products and the pullback of meromorphic families along
induction in stages. -/
theorem refinedIntertwiningAtPoint_of
    (hB : ProductParameterStatement) (hC : RefinedPullbackStatement) :
    RefinedIntertwiningAtPointStatement :=
  ⟨refinedIntertwiningAtPointFor_of realParameterSystem hB.1 hC.1 realPairKernel
      realPairLFactor_denominator_eq_kernel realPairKernel_twist
      (fun _ _ _ _ hx hy => Langlands.LocalFactor.Archimedean.realPairLFactor_perm hx hy)
      (fun _ _ _ _ hx hy => by
        funext a s
        exact Langlands.LocalFactor.Archimedean.realPairEpsilon_perm hx hy _ _ _ _)
      Langlands.Global.FunctionalEquationComparison.CompletedEquationAdapter.realPairLFactor_denominator_ne_zero
      realPairEpsilon_differentiable,
    refinedIntertwiningAtPointFor_of complexParameterSystem hB.2 hC.2 complexPairKernel
      complexPairLFactor_denominator_eq_kernel complexPairKernel_twist
      (fun _ _ _ _ hx hy => Langlands.LocalFactor.Archimedean.complexPairLFactor_perm hx hy)
      (fun _ _ _ _ hx hy => by
        funext a s
        exact Langlands.LocalFactor.Archimedean.complexPairEpsilon_perm hx hy _ _ _ _)
      Langlands.Global.FunctionalEquationComparison.CompletedEquationAdapter.complexPairLFactor_denominator_ne_zero
      complexPairEpsilon_differentiable⟩

end Main

end Langlands.NormalizedIntertwining.Archimedean
