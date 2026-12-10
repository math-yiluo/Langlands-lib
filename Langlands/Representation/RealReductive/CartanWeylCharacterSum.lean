import Langlands.Representation.RealReductive.CartanCoefficientSum
import Langlands.Representation.RealReductive.RhoCoverWeylTranslate

/-! # Finite character families for alternating Weyl expansions -/

set_option autoImplicit false

noncomputable section

namespace Langlands.RealReductive.RealReductiveGroup

universe u v

variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A]
  {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {R : RealReductiveGroup A G} {h : LieSubalgebra ℝ R.lieAlgebra}
  {P : Finset (h →ₗ[ℝ] ℂ)}

/-- The translate of a continuous ρ-cover character by a Cartan normalizer element. -/
def rhoCoverWeylCharacter (hI : R.IsInnerType) (hh : R.IsThetaStableCartan h)
    (hP : R.IsCartanPositiveSystem h P)
    (n : Subgroup.normalizer (R.cartanSubgroup h : Set R.zeroGroup))
    (η : R.rhoCover h P →ₜ* ℂˣ) : R.rhoCover h P →ₜ* ℂˣ :=
  η.comp ⟨rhoCoverWeylHom hI hh hP n, continuous_rhoCoverWeylHom hI hh hP n⟩

/-- As functions with values in `ℂ`, the continuous character translate agrees with the
Weyl translate in the alternating expansion. -/
theorem rhoCoverWeylTranslate_eq_rhoCoverWeylCharacter
    (hI : R.IsInnerType) (hh : R.IsThetaStableCartan h) (hP : R.IsCartanPositiveSystem h P)
    (n : Subgroup.normalizer (R.cartanSubgroup h : Set R.zeroGroup))
    {Q : Finset (h →ₗ[ℝ] ℂ)} (hQ : R.IsConjugatePositiveSystem h (n : R.zeroGroup) P Q)
    (η : R.rhoCover h P →ₜ* ℂˣ) (x : R.rhoCover h P) :
    R.rhoCoverWeylTranslate h (n : R.zeroGroup) P Q (fun y => (η y : ℂ)) x =
      (rhoCoverWeylCharacter hI hh hP n η x : ℂ) :=
  rhoCoverWeylTranslate_eq hI hh hP n hQ (fun y => (η y : ℂ)) x

/-- An alternating Weyl expansion with a continuous seed gives a finite character
family for the numerator. The scalar and the individual coefficients may vanish. -/
theorem exists_rhoCoverCharacterSum_of_weylAlternatingExpansion
    [Finite (R.cartanWeylGroup h)]
    (hI : R.IsInnerType) (hh : R.IsThetaStableCartan h) (hP : R.IsCartanPositiveSystem h P)
    {Θ : R.zeroGroup → ℂ} {η : R.rhoCover h P →ₜ* ℂˣ} {c : ℂ}
    (hExpansion : R.IsWeylAlternatingExpansion h P Θ η.toMonoidHom c) :
    ∃ a : (R.rhoCover h P →ₜ* ℂˣ) →₀ ℂ, ∀ x ∈ R.rhoCoverRegularSet h P,
      R.weylDenominator h P x * Θ x.val.1.val = R.rhoCoverCharacterSum h P a x := by
  classical
  let : Fintype (R.cartanWeylGroup h) := Fintype.ofFinite _
  obtain ⟨ηW, ε, hWeyl, hSum⟩ := hExpansion
  have hCharacters (w : R.cartanWeylGroup h) :
      ∃ χ : R.rhoCover h P →ₜ* ℂˣ, ∀ x, ηW w x = (χ x : ℂ) := by
    obtain ⟨n, rfl⟩ := QuotientGroup.mk_surjective w
    let Q := P.image (R.normalizerTransport hI hh n)
    have hQ :=
      (isConjugatePositiveSystem_iff_eq_image_normalizerTransport hI hh n P Q).2 rfl
    refine ⟨rhoCoverWeylCharacter hI hh hP n η, fun x => ?_⟩
    exact (congrFun (hWeyl n Q hQ).2 x).trans
      (rhoCoverWeylTranslate_eq_rhoCoverWeylCharacter hI hh hP n hQ η x)
  choose χ hχ using hCharacters
  refine ⟨∑ w, Finsupp.single (χ w) (c * ε w), fun x hx => ?_⟩
  rw [hSum x hx, finsum_eq_sum_of_fintype, Finset.mul_sum, map_sum, Finset.sum_apply]
  refine Finset.sum_congr rfl fun w _ => ?_
  simp only [rhoCoverCharacterSum, Finsupp.linearCombination_single, Pi.smul_apply,
    smul_eq_mul, hχ w x, mul_assoc]

end Langlands.RealReductive.RealReductiveGroup
