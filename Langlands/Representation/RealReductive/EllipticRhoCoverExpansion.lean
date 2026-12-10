import Langlands.Representation.RealReductive.CartanRootCharacterExp
import Langlands.Representation.RealReductive.CartanSubgroupRegular
import Langlands.Representation.RealReductive.EllipticRhoCover

/-!
# The alternating expansion on the ρ-cover of an elliptic Cartan subgroup

Let `𝔥` be an elliptic Cartan subalgebra with Cartan subgroup `B`, `P₀` and `P` positive
systems, and suppose that a function `Θ` on `⁰G` satisfies a character formula on `B`
indexed by the Weyl group `W = W(⁰G, B)`:
`Θ(h) ∏_{α ∈ P₀} (1 − ξ_α(h)⁻¹) = (−1)^q Σ_w D(w) Ξ_w(h)` at the regular `h ∈ B`, where
`Ξ_{[n]}(h) = ξ_{n·ρ₀−ρ₀}(h) ψ(n⁻¹ h n)` for a continuous character `ψ` of differential
`λ − ρ₀` and `D([n]) = ε_I(P, n · P)`. Then `Θ` has the signed numerator
`Δ Θ = (−1)^q ε_I(P₀, P) Σ_w ε_I(w) (w · η)` on the ρ-cover of `P`, for the genuine character
`η(h, z) = z ψ(h) ξ_{ρ₀−ρ}(h)` of differential `λ` (`hasSignedCartanNumerator_of_weylFormula`).

The differential of `η` uses `ξ_α(exp Y) = e^{α(Y)}`, which needs one-dimensional root spaces,
and so does the regularity of the regular points of the ρ-cover
(`isRegular_of_mem_rhoCoverRegularSet`).
-/

noncomputable section

set_option autoImplicit false

open scoped TensorProduct

universe u v

namespace Langlands.RealReductive.RealReductiveGroup

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
  [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {R : RealReductiveGroup 𝔸 G} {𝔥 : LieSubalgebra ℝ R.lieAlgebra}

open Classical

/-! ### Evaluating the extension by zero -/

/-- `rhoCoverExtend F` at the coordinates of a point `y` of the ρ-cover is `F y`. -/
theorem rhoCoverExtend_eq {P : Finset (𝔥 →ₗ[ℝ] ℂ)} (F : R.rhoCover 𝔥 P → ℂ)
    (y : R.rhoCover 𝔥 P) {p : R.zeroGroup × ℂ}
    (hp : ((((y : R.cartanSubgroup 𝔥 × ℂˣ).1 : R.zeroGroup)),
      (((y : R.cartanSubgroup 𝔥 × ℂˣ).2 : ℂˣ) : ℂ)) = p) :
    R.rhoCoverExtend 𝔥 P F p = F y := by
  unfold rhoCoverExtend
  split_ifs with hq
  · congr 1
    have hc := hq.choose_spec.trans hp.symm
    exact rhoCover_ext (congrArg Prod.fst hc) (congrArg Prod.snd hc)
  · exact absurd ⟨y, hp⟩ hq

/-! ### Half sums -/

/-- `Σ_P α + 2 Σ_{Q \ P} α = Σ_Q α` for positive systems `P, Q`. -/
theorem sum_add_two_smul_sum_sdiff {P Q : Finset (𝔥 →ₗ[ℝ] ℂ)}
    (hP : R.IsCartanPositiveSystem 𝔥 P) (hQ : R.IsCartanPositiveSystem 𝔥 Q) :
    ∑ α ∈ P, α + 2 • ∑ α ∈ Q \ P, α = ∑ α ∈ Q, α := by
  have h := prod_mul_prod_sdiff_sq (M := Multiplicative (𝔥 →ₗ[ℝ] ℂ)) hP hP hQ
    Multiplicative.ofAdd (fun α _ => rfl)
  have h' := congrArg Multiplicative.toAdd h
  simpa only [toAdd_mul, toAdd_pow, toAdd_prod, toAdd_ofAdd] using h'

/-- `ρ_P + Σ_{Q \ P} α = ρ_Q` for positive systems `P, Q`. -/
theorem rhoFunctional_add_sum_sdiff {P Q : Finset (𝔥 →ₗ[ℝ] ℂ)}
    (hP : R.IsCartanPositiveSystem 𝔥 P) (hQ : R.IsCartanPositiveSystem 𝔥 Q) :
    R.rhoFunctional 𝔥 P + ∑ α ∈ Q \ P, α = R.rhoFunctional 𝔥 Q := by
  rw [rhoFunctional, rhoFunctional, ← sum_add_two_smul_sum_sdiff hP hQ]
  module

/-! ### The differential of `(h, z) ↦ z φ(h)` -/

theorem cartanZeroExp_mem_cartanSubgroup (hh : R.IsCartanSubalgebra 𝔥)
    (Y : R.cartanZeroLieAlgebra 𝔥) : R.cartanZeroExp 𝔥 Y ∈ R.cartanSubgroup 𝔥 := by
  have h := exp_smul_mem_cartanSubgroup hh (R.cartanZeroToCartan 𝔥 Y).2
    (cartanZeroToCartan_mem_lieZeroGroup Y) 1
  convert h using 1
  apply Subtype.ext
  rw [coe_cartanZeroExp]
  exact congrArg R.exp (one_smul ℝ _).symm

/-- **The differential of `(h, z) ↦ z φ(h)`** is `λ` when `φ` has differential `λ − ρ_P` and
the root spaces are one-dimensional. -/
theorem isRhoCoverDifferential_rhoCoverCharacter (hθ : R.IsThetaStableCartan 𝔥)
    (hdim : ∀ α, R.IsCartanRoot 𝔥 α → Module.finrank ℂ (R.cartanRootSpace 𝔥 α) = 1)
    {P : Finset (𝔥 →ₗ[ℝ] ℂ)} (hP : R.IsCartanPositiveSystem 𝔥 P)
    {φ : R.cartanSubgroup 𝔥 →* ℂˣ} {lam : 𝔥 →ₗ[ℝ] ℂ}
    (hφ : ∀ (Y : R.cartanZeroLieAlgebra 𝔥) (b : R.cartanSubgroup 𝔥),
      (b : R.zeroGroup) = R.cartanZeroExp 𝔥 Y →
      ((φ b : ℂˣ) : ℂ) = Complex.exp ((lam - R.rhoFunctional 𝔥 P) (R.cartanZeroToCartan 𝔥 Y))) :
    R.IsRhoCoverDifferential 𝔥 P (R.rhoCoverCharacter 𝔥 P φ) lam := by
  intro x Y
  set Y' := R.cartanZeroToCartan 𝔥 Y with hY'
  let b : R.cartanSubgroup 𝔥 := ⟨R.cartanZeroExp 𝔥 Y, cartanZeroExp_mem_cartanSubgroup hθ.1 Y⟩
  have hξ : ∀ α ∈ P, ((R.cartanRootCharacter 𝔥 α b : ℂˣ) : ℂ) = Complex.exp (α Y') :=
    fun α hα => cartanRootCharacter_cartanZeroExp_of_finrank_one (hdim α (hP.isCartanRoot hα)) Y b rfl
  let e : ℂˣ := Units.mk0 (Complex.exp (R.rhoFunctional 𝔥 P Y')) (Complex.exp_ne_zero _)
  have he : (e : ℂ) ^ 2 = ∏ α ∈ P, Complex.exp (α Y') := by
    rw [← Complex.exp_sum, Units.val_mk0, ← Complex.exp_nat_mul, rhoFunctional,
      LinearMap.smul_apply, LinearMap.sum_apply, Complex.real_smul]
    congr 1
    push_cast
    ring
  have hy : ((x : R.cartanSubgroup 𝔥 × ℂˣ).1 * b, (x : R.cartanSubgroup 𝔥 × ℂˣ).2 * e) ∈
      R.rhoCover 𝔥 P := by
    have hx := x.2
    rw [mem_rhoCover] at hx ⊢
    rw [map_mul, mul_pow, hx]
    congr 1
    apply Units.ext
    rw [Units.val_pow_eq_pow_val, he, rhoSquareCharacter_apply, Units.coe_prod]
    exact (Finset.prod_congr rfl hξ).symm
  rw [rhoCoverExtend_eq (p := R.rhoCoverCurve 𝔥 P (x : R.cartanSubgroup 𝔥 × ℂˣ) Y) _ ⟨_, hy⟩ rfl,
    rhoCoverCharacter_apply, rhoCoverCharacter_apply]
  simp only [map_mul, Units.val_mul]
  rw [hφ Y b rfl, Units.val_mk0, ← hY', LinearMap.sub_apply]
  have hexp : Complex.exp (lam Y') =
      Complex.exp (R.rhoFunctional 𝔥 P Y') * Complex.exp (lam Y' - R.rhoFunctional 𝔥 P Y') := by
    rw [← Complex.exp_add, add_sub_cancel]
  rw [hexp]
  ring

/-! ### The expansion -/

/-- `ξ_{ρ₀−ρ}(h) ξ_{n·ρ₀−ρ₀}(h) = ξ_{n·ρ−ρ}(h) ξ_{ρ₀−ρ}(n⁻¹ h n)`. -/
theorem rhoShiftCharacter_mul_rhoShiftCharacter (hI : R.IsInnerType)
    (hθ : R.IsThetaStableCartan 𝔥) {P₀ P : Finset (𝔥 →ₗ[ℝ] ℂ)}
    (hP₀ : R.IsCartanPositiveSystem 𝔥 P₀) (hP : R.IsCartanPositiveSystem 𝔥 P)
    (n : Subgroup.normalizer (R.cartanSubgroup 𝔥 : Set R.zeroGroup)) (h : R.cartanSubgroup 𝔥) :
    R.rhoShiftCharacter 𝔥 P P₀ h *
        R.rhoShiftCharacter 𝔥 P₀ (P₀.image (R.normalizerTransport hI hθ n)) h =
      R.rhoShiftCharacter 𝔥 P (P.image (R.normalizerTransport hI hθ n)) h *
        R.rhoShiftCharacter 𝔥 P P₀ (R.cartanConj 𝔥 n h) := by
  have hf : ∀ α ∈ P, (fun β => R.cartanRootCharacter 𝔥 β h) (-α) =
      ((fun β => R.cartanRootCharacter 𝔥 β h) α)⁻¹ := fun α _ =>
    cartanRootCharacter_neg (daggerLie_mem_of_isThetaStableCartan hθ) α h
  have hnP := isCartanPositiveSystem_image_normalizerTransport hI hθ hP n
  have hnP₀ := isCartanPositiveSystem_image_normalizerTransport hI hθ hP₀ n
  simp only [rhoShiftCharacter_apply]
  have hconj : ∏ α ∈ P₀ \ P, R.cartanRootCharacter 𝔥 α (R.cartanConj 𝔥 n h) =
      ∏ β ∈ P₀.image (R.normalizerTransport hI hθ n) \ P.image (R.normalizerTransport hI hθ n),
        R.cartanRootCharacter 𝔥 β h := by
    rw [prod_image_sdiff_normalizerTransport hI hθ n P P₀]
    exact Finset.prod_congr rfl fun β _ =>
      (cartanRootCharacter_normalizerTransport hI hθ n β h).symm
  rw [hconj, prod_sdiff_mul_prod_sdiff hP hP hP₀ hnP₀ _ hf,
    prod_sdiff_mul_prod_sdiff hP hP hnP hnP₀ _ hf]

/-- **The signed numerator from a Weyl-indexed character formula on `B`.** -/
theorem hasSignedCartanNumerator_of_weylFormula (hconn : R.IsConnectedRealPoints)
    (hI : R.IsInnerType) (h𝔥 : R.IsEllipticCartan 𝔥)
    (hdim : ∀ α, R.IsCartanRoot 𝔥 α → Module.finrank ℂ (R.cartanRootSpace 𝔥 α) = 1)
    {P₀ P : Finset (𝔥 →ₗ[ℝ] ℂ)} (hP₀ : R.IsCartanPositiveSystem 𝔥 P₀)
    (hP : R.IsCartanPositiveSystem 𝔥 P) (Θ : R.zeroGroup → ℂ) (lam : 𝔥 →ₗ[ℝ] ℂ)
    (ψ : R.cartanSubgroup 𝔥 →* ℂˣ) (hψc : Continuous ψ)
    (hψ : ∀ (Y : R.cartanZeroLieAlgebra 𝔥) (b : R.cartanSubgroup 𝔥),
      (b : R.zeroGroup) = R.cartanZeroExp 𝔥 Y →
      ((ψ b : ℂˣ) : ℂ) = Complex.exp ((lam - R.rhoFunctional 𝔥 P₀) (R.cartanZeroToCartan 𝔥 Y)))
    (Ξ : R.cartanWeylGroup 𝔥 → R.cartanSubgroup 𝔥 → ℂ) (D : R.cartanWeylGroup 𝔥 → ℂ)
    (hΞ : ∀ (n : Subgroup.normalizer (R.cartanSubgroup 𝔥 : Set R.zeroGroup))
      (h : R.cartanSubgroup 𝔥), Ξ (n : R.cartanWeylGroup 𝔥) h =
        ((R.rhoShiftCharacter 𝔥 P₀ (P₀.image (R.normalizerTransport hI h𝔥.1 n)) h : ℂˣ) : ℂ) *
          ((ψ (R.cartanConj 𝔥 n h) : ℂˣ) : ℂ))
    (hD : ∀ (n : Subgroup.normalizer (R.cartanSubgroup 𝔥 : Set R.zeroGroup))
      (P' : Finset (𝔥 →ₗ[ℝ] ℂ)), R.IsConjugatePositiveSystem 𝔥 (n : R.zeroGroup) P P' →
        D (n : R.cartanWeylGroup 𝔥) = R.imaginarySignature 𝔥 P P')
    (hF : ∀ h : R.cartanSubgroup 𝔥, R.IsRegular ((h : R.zeroGroup) : G) →
      Θ h * ∏ α ∈ P₀, (1 - (((R.cartanRootCharacter 𝔥 α h)⁻¹ : ℂˣ) : ℂ)) =
        (-1 : ℂ) ^ ((Module.finrank ℝ R.pSpace - Module.finrank ℝ R.lieSplitComponent) / 2) *
          ∑ᶠ w : R.cartanWeylGroup 𝔥, D w * Ξ w h) :
    R.HasSignedCartanNumerator 𝔥 P₀ P Θ lam := by
  have hθ := h𝔥.1
  have hdag := daggerLie_mem_of_isThetaStableCartan hθ
  set φ : R.cartanSubgroup 𝔥 →* ℂˣ := ψ * R.rhoShiftCharacter 𝔥 P P₀ with hφdef
  have hφc : Continuous φ := hψc.mul (continuous_rhoShiftCharacter P P₀)
  have hφ : ∀ (Y : R.cartanZeroLieAlgebra 𝔥) (b : R.cartanSubgroup 𝔥),
      (b : R.zeroGroup) = R.cartanZeroExp 𝔥 Y →
      ((φ b : ℂˣ) : ℂ) = Complex.exp ((lam - R.rhoFunctional 𝔥 P) (R.cartanZeroToCartan 𝔥 Y)) := by
    intro Y b hb
    have hξ : ∀ α ∈ P₀ \ P, ((R.cartanRootCharacter 𝔥 α b : ℂˣ) : ℂ) =
        Complex.exp (α (R.cartanZeroToCartan 𝔥 Y)) := fun α hα =>
      cartanRootCharacter_cartanZeroExp_of_finrank_one
        (hdim α (hP₀.isCartanRoot (Finset.mem_sdiff.1 hα).1)) Y b hb
    rw [hφdef, MonoidHom.mul_apply, Units.val_mul, hψ Y b hb, rhoShiftCharacter_apply,
      Units.coe_prod, Finset.prod_congr rfl hξ, ← Complex.exp_sum, ← Complex.exp_add,
      ← rhoFunctional_add_sum_sdiff hP hP₀]
    congr 1
    simp only [LinearMap.sub_apply, LinearMap.add_apply, LinearMap.sum_apply]
    ring
  refine ⟨R.rhoCoverCharacter 𝔥 P φ, isGenuineRhoCoverCharacter_rhoCoverCharacter P hφc,
    isRhoCoverDifferential_rhoCoverCharacter hθ hdim hP hφ, ?_⟩
  refine ⟨fun w x => (((x : R.cartanSubgroup 𝔥 × ℂˣ).2 : ℂˣ) : ℂ) *
      ((R.rhoShiftCharacter 𝔥 P P₀ (x : R.cartanSubgroup 𝔥 × ℂˣ).1 : ℂˣ) : ℂ) *
        Ξ w (x : R.cartanSubgroup 𝔥 × ℂˣ).1, D, fun n P' hP' => ⟨hD n P' hP', ?_⟩, ?_⟩
  · funext x
    dsimp only
    rw [rhoCoverWeylTranslate_eq hI hθ hP n hP', rhoCoverCharacter_apply, coe_rhoCoverWeylHom,
      weylConjHom_apply, hΞ, hφdef, MonoidHom.mul_apply]
    have key := congrArg (fun u : ℂˣ => (u : ℂ))
      (rhoShiftCharacter_mul_rhoShiftCharacter hI hθ hP₀ hP n (x : R.cartanSubgroup 𝔥 × ℂˣ).1)
    simp only [Units.val_mul] at key ⊢
    linear_combination
      (((x : R.cartanSubgroup 𝔥 × ℂˣ).2 : ℂˣ) : ℂ) *
        ((ψ (R.cartanConj 𝔥 n (x : R.cartanSubgroup 𝔥 × ℂˣ).1) : ℂˣ) : ℂ) * key
  · intro x hx
    set h := (x : R.cartanSubgroup 𝔥 × ℂˣ).1 with hh
    set z := (x : R.cartanSubgroup 𝔥 × ℂˣ).2 with hz
    have hreg := isRegular_of_mem_rhoCoverRegularSet hconn hθ hP hdim hx
    have hden := weylDenominator_rhoCoverTransferMap hdag hP hP₀ x
    have hden₀ : R.weylDenominator 𝔥 P₀ (rhoCoverTransferMap hdag hP hP₀ x) =
        ((z : ℂ) * ((R.rhoShiftCharacter 𝔥 P P₀ h : ℂˣ) : ℂ)) *
          ∏ α ∈ P₀, (1 - (((R.cartanRootCharacter 𝔥 α h)⁻¹ : ℂˣ) : ℂ)) := by
      rw [rhoShiftCharacter_apply]
      rfl
    have hsq : ((-1 : ℂ) ^ (P₀ \ P).card) * (-1) ^ (P₀ \ P).card = 1 := by
      rw [← mul_pow, neg_one_mul, neg_neg, one_pow]
    have hΔ : R.weylDenominator 𝔥 P x = (-1) ^ (P₀ \ P).card *
        (((z : ℂ) * ((R.rhoShiftCharacter 𝔥 P P₀ h : ℂˣ) : ℂ)) *
          ∏ α ∈ P₀, (1 - (((R.cartanRootCharacter 𝔥 α h)⁻¹ : ℂˣ) : ℂ))) := by
      rw [← hden₀, hden, ← mul_assoc, hsq, one_mul]
    have hε : R.imaginarySignature 𝔥 P₀ P = (-1) ^ (P₀ \ P).card := by
      rw [h𝔥.imaginarySignature_eq hP, card_sdiff_comm hP hP₀]
    have hsum : ∑ᶠ w : R.cartanWeylGroup 𝔥, D w * ((z : ℂ) *
        ((R.rhoShiftCharacter 𝔥 P P₀ h : ℂˣ) : ℂ) * Ξ w h) =
        ((z : ℂ) * ((R.rhoShiftCharacter 𝔥 P P₀ h : ℂˣ) : ℂ)) *
          ∑ᶠ w : R.cartanWeylGroup 𝔥, D w * Ξ w h := by
      rw [mul_finsum]
      exact finsum_congr fun w => by ring
    rw [hsum, hΔ, hε]
    have hF' := hF h hreg
    linear_combination
      (-1 : ℂ) ^ (P₀ \ P).card * ((z : ℂ) * ((R.rhoShiftCharacter 𝔥 P P₀ h : ℂˣ) : ℂ)) * hF'

end Langlands.RealReductive.RealReductiveGroup
