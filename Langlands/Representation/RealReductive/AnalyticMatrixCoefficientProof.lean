import Langlands.Representation.RealReductive.WordVectorAnalytic
import Langlands.Representation.RealReductive.EnvelopingCenterLaplacian
import Langlands.Representation.RealReductive.ProductChartInverse
import Langlands.Representation.RealReductive.CartanDecompositionProof
import Langlands.Representation.RealReductive.SmoothVectorsLie
import Mathlib.Analysis.Analytic.Order

/-!
# Proof of `AnalyticMatrixCoefficientStatement`

Part (a): for a `Z(𝔤_ℂ)`-finite vector `v` of the Harish-Chandra space, `v` is annihilated by a
nonzero polynomial in the Laplacian `Δ = ∑ₐ dπ(1 ⊗ Yₐ)²` of an orthonormal basis adapted to
`𝔨₀ ⊕ 𝔭` (`exists_poly_laplacian_of_isEnvelopingCenterFinite`, through the Casimir element). The
coefficient `s ↦ F (π(exp (s₀ Y₀) ⋯ exp (s_{N-1} Y_{N-1})) v)` is then real analytic at `0`
(`analyticAt_wordVectorFun_nil`, elliptic regularity for the word vectors of `v`), and so is
`t ↦ F (π(x exp (L t)) v)`, since `exp (∑ᵢ zᵢ Yᵢ)` is the product along an analytic change of
variables (`exists_analyticAt_productChart_inverse`).

The argument only uses, for a linear map `S` into a Fréchet representation, that `S` carries
`dπ(1 ⊗ X)` to the Lie derivative along `X` on a `dπ`-stable subspace
(`analyticAt_mul_exp_of_hasLieDerivative`). It therefore also applies to `T` in part (b), with
values in the second representation `π'`, which carries no Harish-Chandra module structure.

Part (b): write `x = k exp Z` (Cartan decomposition). The difference
`t ↦ ℓ(π(k exp (t Z)) w) − ℓ'(π'(k exp (t Z)) T w)` is real analytic on `ℝ` by part (a), and its
`n`-th derivative at `0` is the same difference at `t = 0` for `dπ(1 ⊗ Z)ⁿ w ∈ X`, which vanishes by
hypothesis. Hence it vanishes identically.
-/

noncomputable section
set_option autoImplicit false

open Set Filter Topology
open scoped TensorProduct

namespace Langlands.RealReductive

attribute [local instance 100] LieRing.ofAssociativeRing

universe u v w w'

namespace RealReductiveGroup

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
  [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {R : RealReductiveGroup 𝔸 G}

/-- **Analyticity of word-vector coefficients in linear coordinates.** Under the hypotheses of
`analyticAt_wordVectorFun_nil` on the family `φ` of word vectors, for every continuous linear
functional `F`, every `x ∈ G` and every real-linear map `L : E → 𝔤` from a finite-dimensional
space, `t ↦ F (π(x exp (L t)) φ [])` is real analytic at `0`. -/
theorem analyticAt_wordVector_mul_exp {π : FrechetRepresentation.{v, w} G} {N : ℕ}
    (Y : Module.Basis (Fin N) ℝ R.lieAlgebra) (F : π.Space →L[ℂ] ℂ)
    (φ : List (Fin N) → π.Space)
    (hφ : ∀ (X : R.lieAlgebra) (w : List (Fin N)),
      HasLieDerivativeFrechet R π X (φ w) (∑ a, (Y.repr X a : ℂ) • φ (a :: w)))
    {m : ℕ} {c : ℕ → ℂ} (hc : c m ≠ 0)
    (hrel : ∑ j ∈ Finset.range (m + 1),
      c j • ∑ i : Fin j → Fin N, φ (Langlands.Analysis.squareWord i) = 0)
    (x : G) {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (L : E →ₗ[ℝ] R.lieAlgebra) :
    AnalyticAt ℝ (fun t : E => F (π.action (x * R.exp (L t)) (φ []))) 0 := by
  set F₁ : π.Space →L[ℂ] ℂ := F.comp (π.action x) with hF₁
  set e := EuclideanSpace.equiv (Fin N) ℝ with he
  have hA := analyticAt_wordVectorFun_nil Y F₁ φ hφ hc hrel
  have hg : AnalyticAt ℝ (R.wordVectorFun π Y F₁ φ []) 0 := by
    have h := AnalyticAt.comp_of_eq hA
      ((e.symm : (Fin N → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin N)).analyticAt 0) (map_zero _)
    have e' : (R.wordVectorFun π Y F₁ φ [] ∘ e) ∘
        (e.symm : (Fin N → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin N)) = R.wordVectorFun π Y F₁ φ [] := by
      funext s; simp
    rwa [e'] at h
  obtain ⟨ψ, hψa, hψ0, hψ⟩ := R.exists_analyticAt_productChart_inverse Y
  let C : E →L[ℝ] (Fin N → ℝ) := LinearMap.toContinuousLinearMap (Y.equivFun.toLinearMap ∘ₗ L)
  have hC : ∀ t, C t = Y.equivFun (L t) := fun t => rfl
  have hcomp : AnalyticAt ℝ (R.wordVectorFun π Y F₁ φ [] ∘ (ψ ∘ C)) 0 :=
    AnalyticAt.comp_of_eq hg (AnalyticAt.comp_of_eq hψa (C.analyticAt 0) (map_zero C))
      (by simp [hψ0])
  refine hcomp.congr ?_
  have hev : ∀ᶠ t in 𝓝 (0 : E), R.exp (∑ i, C t i • Y i) = R.productChart Y (ψ (C t)) := by
    have hT : Tendsto C (𝓝 0) (𝓝 0) := by
      have := C.continuous.tendsto 0
      rwa [map_zero] at this
    exact hT.eventually hψ
  filter_upwards [hev] with t ht
  have hL : (∑ i, C t i • Y i) = L t := by
    simp only [hC]
    exact Y.sum_equivFun (L t)
  rw [hL] at ht
  simp only [Function.comp_apply, wordVectorFun, F₁, ContinuousLinearMap.comp_apply]
  rw [ht, map_mul]
  rfl

/-- The derivative of `t ↦ f (π(y exp (t Z)) u)` at every `t`, from a Lie derivative `u'` of `u`
along `Z`. -/
theorem hasDerivAt_coeff_mul_exp_smul {π : FrechetRepresentation.{v, w} G}
    (f : π.Space →L[ℂ] ℂ) (y : G) {Z : R.lieAlgebra} {u u' : π.Space}
    (h : HasLieDerivativeFrechet R π Z u u') (t : ℝ) :
    HasDerivAt (fun s : ℝ => f (π.action (y * R.exp (s • Z)) u))
      (f (π.action (y * R.exp (t • Z)) u')) t :=
  R.hasDerivAt_mul_exp_smul (f := fun g => f (π.action g u)) (f' := fun g => f (π.action g u'))
    (fun y => HasLieDerivativeFrechet.hasDerivAt f y h) y t

section GKModule

variable {V : Type*} [AddCommGroup V] [Module ℂ V]
  {ρ : Representation ℂ R.maximalCompact V} {dπ : R.complexLieAlgebra →ₗ⁅ℂ⁆ Module.End ℂ V}

/-- **Analyticity of coefficients transported by a map compatible with Lie derivatives.** Let
`(ρ, dπ)` be a `(𝔤, K)`-module on `V`, `U` a subspace stable under every `dπ(1 ⊗ X)`, and `S` a
linear map from `V` to a Fréchet representation `π` such that, for `u ∈ U`, `S (dπ(1 ⊗ X) u)` is the
Lie derivative of `S u` along `X`. For a `Z(𝔤_ℂ)`-finite `v ∈ U`, a continuous linear functional
`F`, `x ∈ G` and a real-linear map `L : E → 𝔤` from a finite-dimensional space,
`t ↦ F (π(x exp (L t)) S v)` is real analytic at `0`. -/
theorem analyticAt_mul_exp_of_hasLieDerivative (hGK : R.IsGKModule ρ dπ)
    {π : FrechetRepresentation.{v, w} G} (U : Submodule ℂ V)
    (hU : ∀ (X : R.lieAlgebra), ∀ u ∈ U, dπ ((1 : ℂ) ⊗ₜ[ℝ] X) u ∈ U) (S : V →ₗ[ℂ] π.Space)
    (hS : ∀ (X : R.lieAlgebra), ∀ u ∈ U,
      HasLieDerivativeFrechet R π X (S u) (S (dπ ((1 : ℂ) ⊗ₜ[ℝ] X) u)))
    {v : V} (hvU : v ∈ U) (hv : IsEnvelopingCenterFinite R dπ v) (F : π.Space →L[ℂ] ℂ) (x : G)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (L : E →ₗ[ℝ] R.lieAlgebra) :
    AnalyticAt ℝ (fun t : E => F (π.action (x * R.exp (L t)) (S v))) 0 := by
  obtain ⟨N, Y, s, hY, hs⟩ := R.exists_adapted_orthonormal_basis
  obtain ⟨m, c, hc, hrel⟩ := exists_poly_laplacian_of_isEnvelopingCenterFinite hGK hY hs hv
  set D : Fin N → Module.End ℂ V := fun a => dπ ((1 : ℂ) ⊗ₜ[ℝ] Y a) with hD
  let φ : List (Fin N) → π.Space := fun w => S ((w.map D).prod v)
  have hmem : ∀ w : List (Fin N), (w.map D).prod v ∈ U := by
    intro w
    induction w with
    | nil => simpa using hvU
    | cons a w ih =>
      rw [List.map_cons, List.prod_cons, Module.End.mul_apply]
      exact hU (Y a) _ ih
  have hφ : ∀ (X : R.lieAlgebra) (w : List (Fin N)),
      HasLieDerivativeFrechet R π X (φ w) (∑ a, (Y.repr X a : ℂ) • φ (a :: w)) := by
    intro X w
    have h := hS X _ (hmem w)
    have hX : dπ ((1 : ℂ) ⊗ₜ[ℝ] X) = ∑ a, (Y.repr X a : ℂ) • D a := by
      conv_lhs => rw [← Y.sum_repr X]
      exact dπ_one_tmul_sum dπ (fun a => Y.repr X a) Y
    have e : S (dπ ((1 : ℂ) ⊗ₜ[ℝ] X) ((w.map D).prod v)) =
        ∑ a, (Y.repr X a : ℂ) • φ (a :: w) := by
      rw [hX, LinearMap.sum_apply, map_sum]
      refine Finset.sum_congr rfl fun a _ => ?_
      simp only [LinearMap.smul_apply, map_smul, φ, List.map_cons, List.prod_cons,
        Module.End.mul_apply]
    rw [e] at h
    exact h
  have key : ∀ j : ℕ, ∑ i : Fin j → Fin N, φ (Langlands.Analysis.squareWord i) =
      S ((R.laplacian dπ Y ^ j) v) := by
    intro j
    rw [show R.laplacian dπ Y = ∑ a, D a * D a from rfl,
      Langlands.Analysis.sum_mul_self_pow_eq_sum_squareWord, LinearMap.sum_apply, map_sum]
  have hrel' : ∑ j ∈ Finset.range (m + 1),
      c j • ∑ i : Fin j → Fin N, φ (Langlands.Analysis.squareWord i) = 0 := by
    calc _ = ∑ j ∈ Finset.range (m + 1), c j • S ((R.laplacian dπ Y ^ j) v) := by
          simp only [key]
      _ = S (∑ j ∈ Finset.range (m + 1), c j • (R.laplacian dπ Y ^ j) v) := by
          simp only [map_sum, map_smul]
      _ = 0 := by rw [hrel, map_zero]
  exact analyticAt_wordVector_mul_exp Y F φ hφ hc hrel' x L

/-- The one-parameter form of `analyticAt_mul_exp_of_hasLieDerivative`:
`t ↦ F (π(x exp (t Z)) S v)` is real analytic at every `t₀ ∈ ℝ`. -/
theorem analyticAt_mul_exp_smul_of_hasLieDerivative (hGK : R.IsGKModule ρ dπ)
    {π : FrechetRepresentation.{v, w} G} (U : Submodule ℂ V)
    (hU : ∀ (X : R.lieAlgebra), ∀ u ∈ U, dπ ((1 : ℂ) ⊗ₜ[ℝ] X) u ∈ U) (S : V →ₗ[ℂ] π.Space)
    (hS : ∀ (X : R.lieAlgebra), ∀ u ∈ U,
      HasLieDerivativeFrechet R π X (S u) (S (dπ ((1 : ℂ) ⊗ₜ[ℝ] X) u)))
    {v : V} (hvU : v ∈ U) (hv : IsEnvelopingCenterFinite R dπ v) (F : π.Space →L[ℂ] ℂ) (x : G)
    (Z : R.lieAlgebra) (t₀ : ℝ) :
    AnalyticAt ℝ (fun t : ℝ => F (π.action (x * R.exp (t • Z)) (S v))) t₀ := by
  have h := analyticAt_mul_exp_of_hasLieDerivative hGK U hU S hS hvU hv F (x * R.exp (t₀ • Z))
    (LinearMap.toSpanSingleton ℝ R.lieAlgebra Z)
  have heq : (fun t : ℝ => F (π.action (x * R.exp (t • Z)) (S v))) =
      (fun s : ℝ => F (π.action (x * R.exp (t₀ • Z) *
        R.exp (LinearMap.toSpanSingleton ℝ R.lieAlgebra Z s)) (S v))) ∘ fun t => t - t₀ := by
    funext t
    simp only [Function.comp_apply, LinearMap.toSpanSingleton_apply]
    rw [mul_assoc, ← R.exp_add_smul, add_sub_cancel]
  rw [heq]
  exact AnalyticAt.comp_of_eq h (analyticAt_id.sub analyticAt_const) (sub_self t₀)

end GKModule

end RealReductiveGroup

open RealReductiveGroup in
/-- **Analyticity and determination of `K`-finite, `Z(𝔤_ℂ)`-finite matrix coefficients**
(Wallach 1988, 3.4.9 and Theorem 3.4.11). -/
theorem analyticMatrixCoefficient : AnalyticMatrixCoefficientStatement.{u, v, w, w'} := by
  intro 𝔸 _ _ _ _ _ G _ _ _ R π ρ dπ hHC
  have hGK := hHC.2.2
  have hSπ : ∀ (X : R.lieAlgebra), ∀ u ∈ (⊤ : Submodule ℂ (harishChandraSpace R π)),
      HasLieDerivativeFrechet R π X ((harishChandraSpace R π).subtype u)
        ((harishChandraSpace R π).subtype (dπ ((1 : ℂ) ⊗ₜ[ℝ] X) u)) :=
    fun X u _ => hasLieDerivativeFrechet_dπ hHC X u
  refine ⟨fun v hv ℓ x d L => ?_, ?_⟩
  · exact analyticAt_mul_exp_of_hasLieDerivative hGK ⊤ (fun _ _ _ => trivial) _ hSπ trivial hv
      ℓ x L
  intro π' X T ℓ ℓ' hXZ _hXK hXd _hTK hTd hℓ x w hw
  have hS' : ∀ (Z : R.lieAlgebra), ∀ u ∈ X,
      HasLieDerivativeFrechet R π' Z (((harishChandraSpace R π').subtype ∘ₗ T) u)
        (((harishChandraSpace R π').subtype ∘ₗ T) (dπ ((1 : ℂ) ⊗ₜ[ℝ] Z) u)) := by
    intro Z u hu
    simp only [LinearMap.comp_apply, Submodule.subtype_apply]
    rw [hTd Z u hu]
    have hsm : ((T u : harishChandraSpace R π') : π'.Space) ∈ smoothVectorsFrechet R π' :=
      (T u).2.2
    rw [mem_smoothVectorsFrechet_iff] at hsm
    have hd := (hsm []).1 Z
    rwa [iteratedLieDerivativeFrechet_cons, iteratedLieDerivativeFrechet_nil] at hd
  have hsurj : Function.Surjective R.cartanMap := by
    obtain ⟨⟨Φ, hΦ⟩, -⟩ := cartanDecomposition 𝔸 G R
    rw [← hΦ]
    exact Φ.surjective
  obtain ⟨⟨k, Z⟩, rfl⟩ := hsurj x
  set D := dπ ((1 : ℂ) ⊗ₜ[ℝ] (Z : R.lieAlgebra)) with hD
  let φ : harishChandraSpace R π → ℝ → ℂ := fun u t =>
    ℓ (π.action ((k : G) * R.exp (t • (Z : R.lieAlgebra))) (u : π.Space)) -
      ℓ' (π'.action ((k : G) * R.exp (t • (Z : R.lieAlgebra))) (T u : π'.Space))
  have hderiv : ∀ u ∈ X, deriv (φ u) = φ (D u) := fun u hu => funext fun t =>
    ((hasDerivAt_coeff_mul_exp_smul ℓ (k : G) (hasLieDerivativeFrechet_dπ hHC _ u) t).sub
      (hasDerivAt_coeff_mul_exp_smul ℓ' (k : G) (hS' _ u hu) t)).deriv
  have hmem : ∀ (n : ℕ), ∀ u ∈ X, (D ^ n) u ∈ X := by
    intro n
    induction n with
    | zero => intro u hu; rwa [pow_zero, Module.End.one_apply]
    | succ n ih =>
      intro u hu
      rw [pow_succ', Module.End.mul_apply]
      exact hXd _ _ (ih u hu)
  have hiter : ∀ (n : ℕ), ∀ u ∈ X, iteratedDeriv n (φ u) = φ ((D ^ n) u) := by
    intro n
    induction n with
    | zero => intro u _; rw [iteratedDeriv_zero, pow_zero, Module.End.one_apply]
    | succ n ih =>
      intro u hu
      rw [iteratedDeriv_succ', hderiv u hu, ih _ (hXd _ u hu), pow_succ, Module.End.mul_apply]
  have hanal : ∀ t₀ : ℝ, AnalyticAt ℝ (φ w) t₀ := fun t₀ =>
    (analyticAt_mul_exp_smul_of_hasLieDerivative hGK ⊤ (fun _ _ _ => trivial) _ hSπ trivial
      (hXZ w hw) ℓ (k : G) (Z : R.lieAlgebra) t₀).sub
      (analyticAt_mul_exp_smul_of_hasLieDerivative hGK X hXd _ hS' hw (hXZ w hw) ℓ' (k : G)
        (Z : R.lieAlgebra) t₀)
  have hzero : ∀ n : ℕ, iteratedDeriv n (φ w) 0 = 0 := by
    intro n
    rw [hiter n w hw]
    show ℓ (π.action ((k : G) * R.exp ((0 : ℝ) • (Z : R.lieAlgebra))) _) -
      ℓ' (π'.action ((k : G) * R.exp ((0 : ℝ) • (Z : R.lieAlgebra))) _) = 0
    rw [zero_smul, R.exp_zero, mul_one, sub_eq_zero]
    exact hℓ k _ (hmem n w hw)
  have htop : analyticOrderAt (φ w) 0 = ⊤ := ENat.eq_top_iff_forall_ge.2 fun n =>
    (natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero (hanal 0)).2 fun i _ => hzero i
  have h1 := congrFun ((AnalyticOnNhd.analyticOrderAt_eq_top_iff_eq_zero 0 hanal).1 htop) 1
  rw [R.cartanMap_apply]
  have h2 : φ w 1 = 0 := h1
  simp only [φ, one_smul, sub_eq_zero] at h2
  exact h2

end Langlands.RealReductive
