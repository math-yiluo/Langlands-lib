import Langlands.Representation.RealReductive.RhoCoverWeylTranslate
import Langlands.Representation.RealReductive.DiscreteSeriesCartanCharacterReductionStatement

/-!
# Part (a) of `DiscreteSeriesCartanCharacterStatement` implies the first half of part (b)

`discreteSeriesCartanVanishingReduction` proves `DiscreteSeriesCartanVanishingReductionStatement`.
Let `Δ Θ = c Σ_{w ∈ W(⁰G, B)} ε(w) η_w` on the regular points of the ρ-cover of `P`, with
`ε` at the class of `n` the imaginary signature `ε_I(P, n · P)` and `η_w` at the class of `n` the
translate `n · η₁`, and let `η = n₀ · η` for some `n₀` with `ε_I(P, n₀ · P) = −1`.

* Each translate `n · η₁` is a continuous character, `η₁ ∘ rhoCoverWeylHom n`
  (`rhoCoverWeylTranslate_eq`), so `Δ Θ` is a finite combination of continuous characters and
  the coefficient of `η` is `c` times the sum of `ε(w)` over the `w` with `η_w = η`
  (`isRhoCoverCoefficient_zero_of_sum`).
* Left multiplication by `n₀` permutes these `w`: `η_{n₀ w} = η_w ∘ rhoCoverWeylHom n₀`
  (`rhoCoverWeylHom_mul`), and `η ∘ rhoCoverWeylHom n₀ = η`. It changes the sign of `ε`, since
  `ε_I(P, n₀ n · P) = ε_I(P, n₀ · P) ε_I(P, n · P)` (`imaginarySignature_image_mul`). So the sum
  equals its negative and vanishes (`sum_filter_eq_zero_of_involution`).
-/

noncomputable section

set_option autoImplicit false

namespace Langlands.RealReductive

universe u v w

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
  [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

open Classical

/-- A sum over the elements `i` with `χ i = η` vanishes when an invertible map `σ` of the index
set preserves this condition (in both directions) and changes the sign of the summand. -/
theorem sum_filter_eq_zero_of_involution {ι X : Type*} [Fintype ι] (ε : ι → ℂ) (χ : ι → X)
    (η : X) (σ τ : ι → ι) (hστ : ∀ i, τ (σ i) = i) (hτσ : ∀ i, σ (τ i) = i)
    (hε : ∀ i, ε (σ i) = -ε i) (hσ : ∀ i, χ i = η → χ (σ i) = η)
    (hτ : ∀ i, χ i = η → χ (τ i) = η) :
    ∑ i ∈ Finset.univ.filter (fun i => χ i = η), ε i = 0 := by
  have h : ∑ i ∈ Finset.univ.filter (fun i => χ i = η), ε i =
      -∑ i ∈ Finset.univ.filter (fun i => χ i = η), ε i := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_nbij' σ τ ?_ ?_ ?_ ?_ ?_
    · intro i hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
      exact hσ i hi
    · intro i hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
      exact hτ i hi
    · intro i _
      exact hστ i
    · intro i _
      exact hτσ i
    · intro i _
      rw [hε, neg_neg]
  linear_combination h / 2

namespace RealReductiveGroup

variable {R : RealReductiveGroup 𝔸 G} {𝔥 : LieSubalgebra ℝ R.lieAlgebra}

/-- **The coefficient of `η` in a finite combination of characters**: if
`Δ Θ = c Σ_i ε(i) χ_i` on the regular points for continuous characters `χ_i`, and the `ε(i)` with
`χ_i = η` sum to `0`, then `η` has coefficient `0` in `Δ Θ`. -/
theorem isRhoCoverCoefficient_zero_of_sum {P : Finset (𝔥 →ₗ[ℝ] ℂ)} {Θ : R.zeroGroup → ℂ}
    {η : R.rhoCover 𝔥 P →* ℂˣ} {ι : Type*} [Fintype ι] (c : ℂ) (ε : ι → ℂ)
    (χ : ι → (R.rhoCover 𝔥 P →* ℂˣ)) (hχ : ∀ i, Continuous (χ i))
    (hsum : ∑ i ∈ Finset.univ.filter (fun i => χ i = η), ε i = 0)
    (hΘ : ∀ x ∈ R.rhoCoverRegularSet 𝔥 P,
      R.weylDenominator 𝔥 P x *
          Θ (((x : R.cartanSubgroup 𝔥 × ℂˣ).1 : R.cartanSubgroup 𝔥) : R.zeroGroup) =
        c * ∑ i, ε i * ((χ i x : ℂˣ) : ℂ)) :
    R.IsRhoCoverCoefficient 𝔥 P Θ η 0 := by
  refine ⟨(Finset.univ.image χ).erase η,
    fun η' => c * ∑ i ∈ Finset.univ.filter (fun i => χ i = η'), ε i,
    Finset.notMem_erase η _, ?_, ?_⟩
  · intro η' hη'
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 (Finset.mem_of_mem_erase hη')
    exact hχ i
  · intro x hx
    rw [hΘ x hx, zero_mul, zero_add,
      ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i => χ i = η)]
    have h1 : ∑ i ∈ Finset.univ.filter (fun i => χ i = η), ε i * ((χ i x : ℂˣ) : ℂ) = 0 := by
      rw [Finset.sum_congr rfl fun i hi => by rw [(Finset.mem_filter.1 hi).2],
        ← Finset.sum_mul, hsum, zero_mul]
    have hmaps : ∀ i ∈ Finset.univ.filter (fun i => ¬χ i = η),
        χ i ∈ (Finset.univ.image χ).erase η := fun i hi =>
      Finset.mem_erase.2 ⟨(Finset.mem_filter.1 hi).2, Finset.mem_image_of_mem χ (Finset.mem_univ i)⟩
    have h2 : ∀ η' ∈ (Finset.univ.image χ).erase η,
        ∑ i ∈ (Finset.univ.filter (fun i => ¬χ i = η)).filter (fun i => χ i = η'),
            c * (ε i * ((χ i x : ℂˣ) : ℂ)) =
          (c * ∑ i ∈ Finset.univ.filter (fun i => χ i = η'), ε i) * ((η' x : ℂˣ) : ℂ) := by
      intro η' hη'
      have hne : η' ≠ η := Finset.ne_of_mem_erase hη'
      rw [Finset.filter_filter, mul_assoc, Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr ?_ fun i hi => ?_
      · ext i
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨fun h => h.2, fun h => ⟨h ▸ hne, h⟩⟩
      · rw [(Finset.mem_filter.1 hi).2]
    rw [h1, zero_add, Finset.mul_sum, ← Finset.sum_fiberwise_of_maps_to hmaps]
    exact Finset.sum_congr rfl h2

end RealReductiveGroup

open RealReductiveGroup

/-- **Part (a) implies the first half of part (b)**: a genuine character `η` fixed by an
element of the normalizer of imaginary signature `−1` has coefficient `0` in `Δ Θ`. -/
theorem discreteSeriesCartanVanishingReduction (R : RealReductiveGroup 𝔸 G) :
    DiscreteSeriesCartanVanishingReductionStatement.{u, v, w} R := by
  intro hexp hconn hR 𝔥 hell P hP μ hμ η _ hfix δ χ Θ hδ hΘ
  obtain ⟨η₁, c, hη₁, ηW, ε, hW, hexpand⟩ := hexp hconn 𝔥 hell P hP μ hμ δ χ Θ hδ hΘ
  obtain ⟨n₀, P₀, hP₀, hsign, hfixη⟩ := hfix
  have hI : R.IsInnerType := hR
  have hh : R.IsThetaStableCartan 𝔥 := hell.1
  have : Finite (R.cartanWeylGroup 𝔥) := R.finite_cartanWeylGroup_of_thetaStable hI hh
  let : Fintype (R.cartanWeylGroup 𝔥) := Fintype.ofFinite _
  have hconj : ∀ n : Subgroup.normalizer (R.cartanSubgroup 𝔥 : Set R.zeroGroup),
      R.IsConjugatePositiveSystem 𝔥 (n : R.zeroGroup) P
        (P.image (R.normalizerTransport hI hh n)) := fun n =>
    (isConjugatePositiveSystem_iff_eq_image_normalizerTransport hI hh n P _).2 rfl
  -- the translates and signs at classes of normalizer elements
  have htr : ∀ n : Subgroup.normalizer (R.cartanSubgroup 𝔥 : Set R.zeroGroup),
      ηW (n : R.cartanWeylGroup 𝔥) =
        fun x => ((η₁ (rhoCoverWeylHom hI hh hP n x) : ℂˣ) : ℂ) := by
    intro n
    rw [(hW n _ (hconj n)).2]
    funext x
    exact rhoCoverWeylTranslate_eq hI hh hP n (hconj n) _ x
  have hε : ∀ n : Subgroup.normalizer (R.cartanSubgroup 𝔥 : Set R.zeroGroup),
      ε (n : R.cartanWeylGroup 𝔥) =
        R.imaginarySignature 𝔥 P (P.image (R.normalizerTransport hI hh n)) := fun n =>
    (hW n _ (hconj n)).1
  -- representatives and the characters `η_w`
  have hrep : ∀ w : R.cartanWeylGroup 𝔥,
      ((Quotient.out w : Subgroup.normalizer (R.cartanSubgroup 𝔥 : Set R.zeroGroup)) :
        R.cartanWeylGroup 𝔥) = w := fun w => QuotientGroup.out_eq' w
  let χw : R.cartanWeylGroup 𝔥 → (R.rhoCover 𝔥 P →* ℂˣ) := fun w =>
    η₁.comp (rhoCoverWeylHom hI hh hP (Quotient.out w))
  have hχw : ∀ w, ηW w = fun x => ((χw w x : ℂˣ) : ℂ) := by
    intro w
    conv_lhs => rw [← hrep w]
    exact htr _
  have hsmulmk : ∀ (m : Subgroup.normalizer (R.cartanSubgroup 𝔥 : Set R.zeroGroup))
      (w : R.cartanWeylGroup 𝔥),
      m • w = ((m * Quotient.out w : Subgroup.normalizer (R.cartanSubgroup 𝔥 : Set R.zeroGroup)) :
        R.cartanWeylGroup 𝔥) := by
    intro m w
    conv_lhs => rw [← hrep w]
    rw [MulAction.Quotient.smul_mk, smul_eq_mul]
  have hsmul : ∀ (m : Subgroup.normalizer (R.cartanSubgroup 𝔥 : Set R.zeroGroup))
      (w : R.cartanWeylGroup 𝔥) (x : R.rhoCover 𝔥 P),
      χw (m • w) x = χw w (rhoCoverWeylHom hI hh hP m x) := by
    intro m w x
    apply Units.ext
    have e1 : ((χw (m • w) x : ℂˣ) : ℂ) = ηW (m • w) x := by rw [hχw]
    rw [e1, hsmulmk, htr]
    beta_reduce
    rw [rhoCoverWeylHom_mul]
    rfl
  -- `η` is fixed by `n₀` and by `n₀⁻¹`
  have hfixW : ∀ x, η (rhoCoverWeylHom hI hh hP n₀ x) = η x := by
    intro x
    apply Units.ext
    rw [hfixη x, rhoCoverWeylTranslate_eq hI hh hP n₀ hP₀]
  have hfixW' : ∀ x, η (rhoCoverWeylHom hI hh hP n₀⁻¹ x) = η x := by
    intro x
    rw [← hfixW (rhoCoverWeylHom hI hh hP n₀⁻¹ x), ← rhoCoverWeylHom_mul, inv_mul_cancel,
      rhoCoverWeylHom_one]
  -- the sign changes under `n₀`
  have hP₀' := (isConjugatePositiveSystem_iff_eq_image_normalizerTransport hI hh n₀ P P₀).1 hP₀
  have hεsmul : ∀ w, ε (n₀ • w) = -ε w := by
    intro w
    rw [hsmulmk, hε, imaginarySignature_image_mul hI hh hP, ← hP₀', hsign, ← hε, hrep]
    ring
  have hsum : ∑ w ∈ Finset.univ.filter (fun w => χw w = η), ε w = 0 := by
    refine sum_filter_eq_zero_of_involution ε χw η (n₀ • ·) (n₀⁻¹ • ·)
      (fun w => inv_smul_smul n₀ w) (fun w => smul_inv_smul n₀ w) hεsmul ?_ ?_
    · intro w hw
      ext x
      rw [hsmul, hw, hfixW]
    · intro w hw
      ext x
      rw [hsmul, hw, hfixW']
  refine isRhoCoverCoefficient_zero_of_sum c ε χw
    (fun w => hη₁.1.comp (continuous_rhoCoverWeylHom hI hh hP _)) hsum fun x hx => ?_
  rw [hexpand x hx, finsum_eq_sum_of_fintype]
  congr 1
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [hχw w]

end Langlands.RealReductive
