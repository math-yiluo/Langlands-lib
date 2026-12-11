import Langlands.Representation.RealReductive.RhoCoverWeylTranslate
import Mathlib.LinearAlgebra.LinearIndependent.Basic

/-! # A Weyl expansion at a character with nonzero coefficient -/

set_option autoImplicit false

noncomputable section

namespace Langlands.RealReductive.RealReductiveGroup

open Classical

private theorem exists_term_of_nonzero_character_coefficient {L ι : Type*}
    [Monoid L] [TopologicalSpace L] {U : Set L} (hU : Dense U)
    {ψ : L →* ℂˣ} (hψ : Continuous ψ) {b : ℂ} (hb : b ≠ 0)
    (s : Finset (L →* ℂˣ)) (p : (L →* ℂˣ) → ℂ) (hNotMem : ψ ∉ s)
    (hCont : ∀ φ ∈ s, Continuous φ)
    (t : Finset ι) (φ : ι → L →* ℂˣ) (q : ι → ℂ) (hφ : ∀ i ∈ t, Continuous (φ i))
    (hEq : ∀ x ∈ U, b * (ψ x : ℂ) + ∑ χ ∈ s, p χ * (χ x : ℂ) =
      ∑ i ∈ t, q i * (φ i x : ℂ)) :
    ∃ i ∈ t, φ i = ψ ∧ q i ≠ 0 := by
  let val (χ : L →* ℂˣ) (x : L) : ℂ := χ x
  let e (χ : L →* ℂˣ) := (Units.coeHom ℂ).comp χ
  have he : Function.Injective e := by
    intro χ χ' h
    apply MonoidHom.ext
    intro x
    exact Units.ext (DFunLike.congr_fun h x)
  have hLI : LinearIndependent ℂ val := (linearIndependent_monoidHom L ℂ).comp e he
  let V : Set (L →* ℂˣ) := (s : Set (L →* ℂˣ)) ∪ {χ | ∃ i ∈ t, φ i = χ ∧ q i ≠ 0}
  let E := Submodule.span ℂ (val '' V)
  have hLeft : (∑ χ ∈ s, p χ • val χ) ∈ E :=
    Submodule.sum_mem _ fun χ hχ => Submodule.smul_mem _ _
      (Submodule.subset_span (Set.mem_image_of_mem _ (Or.inl hχ)))
  have hRight : (∑ i ∈ t, q i • val (φ i)) ∈ E := by
    refine Submodule.sum_mem _ fun i hi => ?_
    by_cases h : q i = 0
    · rw [h, zero_smul]
      exact E.zero_mem
    · exact Submodule.smul_mem _ _ (Submodule.subset_span
        (Set.mem_image_of_mem _ (Or.inr ⟨i, hi, rfl, h⟩)))
  have hAll (x : L) : b * val ψ x + ∑ χ ∈ s, p χ * val χ x =
      ∑ i ∈ t, q i * val (φ i) x := by
    apply closure_minimal (s := U) hEq ?_ (hU x)
    exact isClosed_eq
      ((continuous_const.mul (Units.continuous_val.comp hψ)).add
        (continuous_finsetSum _ fun χ hχ => continuous_const.mul (Units.continuous_val.comp (hCont χ hχ))))
      (continuous_finsetSum _ fun i hi => continuous_const.mul (Units.continuous_val.comp (hφ i hi)))
  have hv : b • val ψ = (∑ i ∈ t, q i • val (φ i)) - ∑ χ ∈ s, p χ • val χ := by
    funext x
    simpa only [Pi.smul_apply, smul_eq_mul, Pi.sub_apply, Finset.sum_apply] using eq_sub_of_add_eq (hAll x)
  have hMem : val ψ ∈ E :=
    (Submodule.smul_mem_iff _ hb).mp (hv ▸ E.sub_mem hRight hLeft)
  by_contra! h
  exact hLI.notMem_span_image (s := V) (fun hψV =>
    hψV.elim hNotMem (fun ⟨i, hi, heq, hq⟩ => hq (h i hi heq))) hMem

universe u v

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] {R : RealReductiveGroup 𝔸 G} {𝔥 : LieSubalgebra ℝ R.lieAlgebra}
  {Φ : Finset (𝔥 →ₗ[ℝ] ℂ)}

/-- In a Weyl expansion with a nonzero coefficient at `ψ`, one can write
every Weyl term using translates of `ψ` and a single nonzero scalar. -/
theorem exists_weylSum_at_nonzero_coefficient
    (hInner : R.IsInnerType) (h𝔥 : R.IsThetaStableCartan 𝔥)
    (hΦ : R.IsCartanPositiveSystem 𝔥 Φ) (hDense : Dense (R.rhoCoverRegularSet 𝔥 Φ))
    [Fintype (R.cartanWeylGroup 𝔥)]
    {Θ : R.zeroGroup → ℂ} {η ψ : R.rhoCover 𝔥 Φ →* ℂˣ} (hη : Continuous η) (hψ : Continuous ψ)
    {c b : ℂ} (hExpansion : R.IsWeylAlternatingExpansion 𝔥 Φ Θ η c)
    (hb : b ≠ 0) (hCoefficient : R.IsRhoCoverCoefficient 𝔥 Φ Θ ψ b) :
    ∃ d : ℂ, d ≠ 0 ∧
      ∃ n : R.cartanWeylGroup 𝔥 → Subgroup.normalizer (R.cartanSubgroup 𝔥 : Set R.zeroGroup),
        ∀ x ∈ R.rhoCoverRegularSet 𝔥 Φ,
          R.weylDenominator 𝔥 Φ x * Θ (x.val.1 : R.zeroGroup) =
            d * ∑ w, R.imaginarySignature 𝔥 Φ (Φ.image (R.normalizerTransport hInner h𝔥 (n w))) *
              (ψ (rhoCoverWeylHom hInner h𝔥 hΦ (n w) x) : ℂ) := by
  obtain ⟨ηW, ε, hWeyl, hSum⟩ := hExpansion
  obtain ⟨s, p, hNotMem, hCont, hCoefficient⟩ := hCoefficient
  let rep (w : R.cartanWeylGroup 𝔥) := (QuotientGroup.mk_surjective w).choose
  have hRep (w : R.cartanWeylGroup 𝔥) : (rep w : R.cartanWeylGroup 𝔥) = w :=
    (QuotientGroup.mk_surjective w).choose_spec
  let W := rhoCoverWeylHom hInner h𝔥 hΦ
  let sign (n : Subgroup.normalizer (R.cartanSubgroup 𝔥 : Set R.zeroGroup)) :=
    R.imaginarySignature 𝔥 Φ (Φ.image (R.normalizerTransport hInner h𝔥 n))
  have hSign (w : R.cartanWeylGroup 𝔥) : ε w = sign (rep w) := by
    have h := (hWeyl (rep w) _
      ((isConjugatePositiveSystem_iff_eq_image_normalizerTransport hInner h𝔥 (rep w) Φ _).mpr rfl)).1
    rwa [hRep] at h
  let η' (w : R.cartanWeylGroup 𝔥) := η.comp (W (rep w))
  have hη' (w : R.cartanWeylGroup 𝔥) (x : R.rhoCover 𝔥 Φ) : ηW w x = (η' w x : ℂ) := by
    have hP' := (isConjugatePositiveSystem_iff_eq_image_normalizerTransport hInner h𝔥
      (rep w) Φ (Φ.image (R.normalizerTransport hInner h𝔥 (rep w)))).mpr rfl
    have h := (hWeyl (rep w) _ hP').2
    rw [hRep] at h
    rw [h, rhoCoverWeylTranslate_eq hInner h𝔥 hΦ (rep w) hP']
    rfl
  have hSum' (x : R.rhoCover 𝔥 Φ) (hx : x ∈ R.rhoCoverRegularSet 𝔥 Φ) :
      R.weylDenominator 𝔥 Φ x * Θ (x.val.1 : R.zeroGroup) =
        c * ∑ w, sign (rep w) * (η' w x : ℂ) := by
    rw [hSum x hx, finsum_eq_sum_of_fintype]
    simp only [hSign, hη']
  obtain ⟨w₀, _, hw₀, hcw₀⟩ := exists_term_of_nonzero_character_coefficient hDense hψ hb
    s p hNotMem hCont Finset.univ η' (fun w => c * sign (rep w))
    (fun w _ => hη.comp (continuous_rhoCoverWeylHom hInner h𝔥 hΦ (rep w))) (by
      intro x hx
      rw [← hCoefficient x hx, hSum' x hx, Finset.mul_sum]
      simp only [mul_assoc])
  let n₀ := rep w₀
  let n (w : R.cartanWeylGroup 𝔥) := rep w * n₀⁻¹
  have hProd (w : R.cartanWeylGroup 𝔥) : n w * n₀ = rep w := inv_mul_cancel_right _ _
  refine ⟨c * sign n₀, hcw₀, n, ?_⟩
  intro x hx
  rw [hSum' x hx, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun w _ => ?_
  have ht : ψ (W (n w) x) = η' w x := by
    rw [← hw₀]
    change η (W n₀ (W (n w) x)) = η (W (rep w) x)
    rw [← rhoCoverWeylHom_mul hInner h𝔥 hΦ, hProd]
  have hsgn : sign (rep w) = sign (n w) * sign n₀ := by
    rw [← hProd w]
    exact imaginarySignature_image_mul hInner h𝔥 hΦ (n w) n₀
  rw [ht, hsgn]
  ring

end Langlands.RealReductive.RealReductiveGroup
