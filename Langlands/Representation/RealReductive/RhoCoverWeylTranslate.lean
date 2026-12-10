import Langlands.Representation.RealReductive.CartanRootTransport
import Langlands.Representation.RealReductive.CartanRootCharacterContinuous
import Langlands.Representation.RealReductive.CartanWeylFinite
import Langlands.Representation.RealReductive.DiscreteSeriesCartanCharacterStatement

/-!
# Weyl translates on the ρ-cover of a θ-stable Cartan subgroup

For a linear real reductive group `R` of inner type, a θ-stable Cartan subalgebra `𝔥` with
Cartan subgroup `B ⊆ ⁰G`, a positive system `P` and an element `n` of the normalizer of `B`, this
module shows that the Weyl translate `(n · F)(h, z) = F(n⁻¹ h n, z ξ_{ρ'−ρ}(h))`
(`rhoCoverWeylTranslate`, with `P' = n · P`) is composition with a continuous endomorphism
`rhoCoverWeylHom n` of the ρ-cover `B̃` of `P` (`rhoCoverWeylTranslate_eq`), and that these
endomorphisms and the imaginary signatures `ε_I(P, n · P)` compose correctly:

* `rhoCoverWeylHom (n₀ n) = rhoCoverWeylHom n ∘ rhoCoverWeylHom n₀` and `rhoCoverWeylHom 1 = id`;
* `ε_I(P, n₀ n · P) = ε_I(P, n₀ · P) ε_I(P, n · P)`.

The computations rest on a folding formula for products over subsets of the roots: for a
function `f` from the roots to a commutative group with `f(−α) = f(α)⁻¹`, a product over any
finite set `S` of roots is a product over `P` with exponents in `{−1, 0, 1}`
(`prod_eq_prod_zpow`). It gives the cocycle identity
`∏_{Q'' \ Q} f = ∏_{Q' \ Q} f · ∏_{Q'' \ Q'} f` for positive systems `Q, Q', Q''`, which is used
both for `f(α) = ξ_α(h)` (by `cartanRootCharacter_neg`) and for the sign `f(α) = −1` on
imaginary roots, `1` otherwise.
-/

noncomputable section

set_option autoImplicit false

open scoped TensorProduct

namespace Langlands.RealReductive

universe u v

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
  [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {R : RealReductiveGroup 𝔸 G}

namespace RealReductiveGroup

variable {𝔥 : LieSubalgebra ℝ R.lieAlgebra}

open Classical

/-! ### Products over positive systems -/

theorem IsCartanPositiveSystem.isCartanRoot {P : Finset (𝔥 →ₗ[ℝ] ℂ)}
    (hP : R.IsCartanPositiveSystem 𝔥 P) {α : 𝔥 →ₗ[ℝ] ℂ} (hα : α ∈ P) : R.IsCartanRoot 𝔥 α :=
  (hP.1 α).2 (Or.inl hα)

theorem IsCartanPositiveSystem.neg_mem_iff {P : Finset (𝔥 →ₗ[ℝ] ℂ)}
    (hP : R.IsCartanPositiveSystem 𝔥 P) {α : 𝔥 →ₗ[ℝ] ℂ} (hα : R.IsCartanRoot 𝔥 α) :
    -α ∈ P ↔ α ∉ P := by
  constructor
  · intro h h'
    exact hP.2.1 α h' h
  · intro h
    rcases (hP.1 α).1 hα with h' | h'
    · exact absurd h' h
    · exact h'

theorem IsCartanPositiveSystem.isImaginaryCartanRoot_neg_iff {P : Finset (𝔥 →ₗ[ℝ] ℂ)}
    (hP : R.IsCartanPositiveSystem 𝔥 P) {α : 𝔥 →ₗ[ℝ] ℂ} (hα : α ∈ P) :
    R.IsImaginaryCartanRoot 𝔥 (-α) ↔ R.IsImaginaryCartanRoot 𝔥 α := by
  have hr : R.IsCartanRoot 𝔥 α := hP.isCartanRoot hα
  have hr' : R.IsCartanRoot 𝔥 (-α) := (hP.1 (-α)).2 (Or.inr (by rwa [neg_neg]))
  simp only [IsImaginaryCartanRoot, hr, hr', true_and, LinearMap.neg_apply, Complex.neg_re,
    neg_eq_zero]

/-- **Folding a product over roots onto a positive system**: if `f(−α) = f(α)⁻¹` for `α ∈ P`,
then the product of `f` over a finite set `S` of roots is
`∏_{α ∈ P} f(α)^{[α ∈ S] − [−α ∈ S]}`. -/
theorem prod_eq_prod_zpow {M : Type*} [CommGroup M] {P S : Finset (𝔥 →ₗ[ℝ] ℂ)}
    (hP : R.IsCartanPositiveSystem 𝔥 P) (hS : ∀ β ∈ S, R.IsCartanRoot 𝔥 β)
    (f : (𝔥 →ₗ[ℝ] ℂ) → M) (hf : ∀ α ∈ P, f (-α) = (f α)⁻¹) :
    ∏ β ∈ S, f β =
      ∏ α ∈ P, f α ^ ((if α ∈ S then 1 else 0) - (if -α ∈ S then 1 else 0) : ℤ) := by
  have hpt : ∀ α ∈ P, f α ^ ((if α ∈ S then 1 else 0) - (if -α ∈ S then 1 else 0) : ℤ) =
      (if α ∈ S then f α else 1) * (if -α ∈ S then f (-α) else 1) := by
    intro α hα
    rw [hf α hα]
    by_cases h1 : α ∈ S <;> by_cases h2 : -α ∈ S <;> simp [h1, h2]
  rw [← Finset.prod_filter_mul_prod_filter_not S (· ∈ P), Finset.prod_congr rfl hpt,
    Finset.prod_mul_distrib, ← Finset.prod_filter, ← Finset.prod_filter]
  congr 1
  · refine Finset.prod_congr ?_ fun _ _ => rfl
    ext α
    simp only [Finset.mem_filter]
    exact and_comm
  · refine Finset.prod_nbij' (fun β => -β) (fun α => -α) ?_ ?_ ?_ ?_ ?_
    · intro β hβ
      simp only [Finset.mem_filter] at hβ ⊢
      exact ⟨(hP.neg_mem_iff (hS β hβ.1)).2 hβ.2, by rw [neg_neg]; exact hβ.1⟩
    · intro α hα
      simp only [Finset.mem_filter] at hα ⊢
      exact ⟨hα.2, hP.2.1 α hα.1⟩
    · intro β _
      exact neg_neg β
    · intro α _
      exact neg_neg α
    · intro β _
      rw [neg_neg]

/-- The product of `f` over `Q' \ Q` for positive systems `Q, Q'`, folded onto `P`. -/
theorem prod_sdiff_eq_prod_zpow {M : Type*} [CommGroup M] {P Q Q' : Finset (𝔥 →ₗ[ℝ] ℂ)}
    (hP : R.IsCartanPositiveSystem 𝔥 P) (hQ : R.IsCartanPositiveSystem 𝔥 Q)
    (hQ' : R.IsCartanPositiveSystem 𝔥 Q') (f : (𝔥 →ₗ[ℝ] ℂ) → M)
    (hf : ∀ α ∈ P, f (-α) = (f α)⁻¹) :
    ∏ β ∈ Q' \ Q, f β =
      ∏ α ∈ P, f α ^ ((if α ∈ Q' then 1 else 0) - (if α ∈ Q then 1 else 0) : ℤ) := by
  rw [prod_eq_prod_zpow hP (fun β hβ => hQ'.isCartanRoot (Finset.mem_sdiff.1 hβ).1) f hf]
  refine Finset.prod_congr rfl fun α hα => ?_
  congr 1
  have hr := hP.isCartanRoot hα
  have h1 := hQ.neg_mem_iff hr
  have h2 := hQ'.neg_mem_iff hr
  simp only [Finset.mem_sdiff, h1, h2]
  by_cases a : α ∈ Q <;> by_cases b : α ∈ Q' <;> simp [a, b]

/-- **The cocycle identity** `∏_{Q' \ Q} f · ∏_{Q'' \ Q'} f = ∏_{Q'' \ Q} f` for positive
systems `Q, Q', Q''`. -/
theorem prod_sdiff_mul_prod_sdiff {M : Type*} [CommGroup M] {P Q Q' Q'' : Finset (𝔥 →ₗ[ℝ] ℂ)}
    (hP : R.IsCartanPositiveSystem 𝔥 P) (hQ : R.IsCartanPositiveSystem 𝔥 Q)
    (hQ' : R.IsCartanPositiveSystem 𝔥 Q') (hQ'' : R.IsCartanPositiveSystem 𝔥 Q'')
    (f : (𝔥 →ₗ[ℝ] ℂ) → M) (hf : ∀ α ∈ P, f (-α) = (f α)⁻¹) :
    (∏ β ∈ Q' \ Q, f β) * ∏ β ∈ Q'' \ Q', f β = ∏ β ∈ Q'' \ Q, f β := by
  rw [prod_sdiff_eq_prod_zpow hP hQ hQ' f hf, prod_sdiff_eq_prod_zpow hP hQ' hQ'' f hf,
    prod_sdiff_eq_prod_zpow hP hQ hQ'' f hf, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun α _ => ?_
  rw [← zpow_add]
  congr 1
  ring

/-- `∏_{Q \ Q'} f = (∏_{Q' \ Q} f)⁻¹` for positive systems `Q, Q'`. -/
theorem prod_sdiff_swap {M : Type*} [CommGroup M] {P Q Q' : Finset (𝔥 →ₗ[ℝ] ℂ)}
    (hP : R.IsCartanPositiveSystem 𝔥 P) (hQ : R.IsCartanPositiveSystem 𝔥 Q)
    (hQ' : R.IsCartanPositiveSystem 𝔥 Q') (f : (𝔥 →ₗ[ℝ] ℂ) → M)
    (hf : ∀ α ∈ P, f (-α) = (f α)⁻¹) :
    ∏ β ∈ Q \ Q', f β = (∏ β ∈ Q' \ Q, f β)⁻¹ := by
  rw [prod_sdiff_eq_prod_zpow hP hQ' hQ f hf, prod_sdiff_eq_prod_zpow hP hQ hQ' f hf,
    ← Finset.prod_inv_distrib]
  refine Finset.prod_congr rfl fun α _ => ?_
  rw [← zpow_neg]
  congr 1
  ring

/-- `∏_Q f · (∏_{Q' \ Q} f)² = ∏_{Q'} f` for positive systems `Q, Q'`: `2ρ + 2(ρ' − ρ) = 2ρ'`. -/
theorem prod_mul_prod_sdiff_sq {M : Type*} [CommGroup M] {P Q Q' : Finset (𝔥 →ₗ[ℝ] ℂ)}
    (hP : R.IsCartanPositiveSystem 𝔥 P) (hQ : R.IsCartanPositiveSystem 𝔥 Q)
    (hQ' : R.IsCartanPositiveSystem 𝔥 Q') (f : (𝔥 →ₗ[ℝ] ℂ) → M)
    (hf : ∀ α ∈ P, f (-α) = (f α)⁻¹) :
    (∏ β ∈ Q, f β) * (∏ β ∈ Q' \ Q, f β) ^ 2 = ∏ β ∈ Q', f β := by
  rw [← Finset.prod_inter_mul_prod_sdiff Q Q' f, ← Finset.prod_inter_mul_prod_sdiff Q' Q f,
    prod_sdiff_swap hP hQ hQ' f hf, Finset.inter_comm Q Q']
  group

/-! ### The imaginary signature as a product -/

variable (R 𝔥) in
/-- The sign `−1` on imaginary roots and `1` on every other functional. -/
def imaginaryRootSign (α : 𝔥 →ₗ[ℝ] ℂ) : ℂˣ :=
  if R.IsImaginaryCartanRoot 𝔥 α then -1 else 1

theorem imaginaryRootSign_neg {P : Finset (𝔥 →ₗ[ℝ] ℂ)} (hP : R.IsCartanPositiveSystem 𝔥 P) :
    ∀ α ∈ P, R.imaginaryRootSign 𝔥 (-α) = (R.imaginaryRootSign 𝔥 α)⁻¹ := by
  intro α hα
  simp only [imaginaryRootSign, hP.isImaginaryCartanRoot_neg_iff hα]
  split_ifs <;> simp

theorem imaginarySignature_eq_prod (P P' : Finset (𝔥 →ₗ[ℝ] ℂ)) :
    R.imaginarySignature 𝔥 P P' = ((∏ α ∈ P' \ P, R.imaginaryRootSign 𝔥 α : ℂˣ) : ℂ) := by
  rw [imaginarySignature, Units.coe_prod]
  simp only [imaginaryRootSign, apply_ite Units.val, Units.val_neg, Units.val_one]
  rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const_one, mul_one]

/-! ### The normalizer of the Cartan subgroup -/

theorem daggerLie_mem_of_isThetaStableCartan (hh : R.IsThetaStableCartan 𝔥) :
    ∀ X ∈ 𝔥, R.daggerLie X ∈ 𝔥 := by
  intro X hX
  have he : R.lieCartan X ∈ 𝔥.toSubmodule.map R.lieCartan := ⟨X, hX, rfl⟩
  rw [hh.2] at he
  change -(R.daggerLie X) ∈ 𝔥.toSubmodule at he
  change R.daggerLie X ∈ 𝔥.toSubmodule
  simpa only [neg_neg] using 𝔥.toSubmodule.neg_mem he

theorem conjSubalgebra_eq_of_mem_normalizer (hI : R.IsInnerType) (hh : R.IsThetaStableCartan 𝔥)
    {n : R.zeroGroup} (hn : n ∈ Subgroup.normalizer (R.cartanSubgroup 𝔥 : Set R.zeroGroup)) :
    R.conjSubalgebra (n : G) 𝔥 = 𝔥 :=
  (R.mem_cartanNormalizer_iff hI hh.1 (fun _ hX _ hY => R.commute_of_mem_cartan hh.1 hX hY)
    n).1 hn

variable (R 𝔥) in
/-- `h ↦ n⁻¹ h n` on the Cartan subgroup, for `n` in its normalizer. -/
def cartanConj (n : Subgroup.normalizer (R.cartanSubgroup 𝔥 : Set R.zeroGroup)) :
    R.cartanSubgroup 𝔥 →* R.cartanSubgroup 𝔥 where
  toFun h := ⟨(n : R.zeroGroup)⁻¹ * h * n,
    (Subgroup.mem_normalizer_iff''.1 n.2 h).1 h.2⟩
  map_one' := Subtype.ext (by simp)
  map_mul' h h' := Subtype.ext (by simp only [Subgroup.coe_mul]; group)

@[simp] theorem coe_cartanConj (n : Subgroup.normalizer (R.cartanSubgroup 𝔥 : Set R.zeroGroup))
    (h : R.cartanSubgroup 𝔥) :
    ((R.cartanConj 𝔥 n h : R.cartanSubgroup 𝔥) : R.zeroGroup) = (n : R.zeroGroup)⁻¹ * h * n :=
  rfl

theorem continuous_cartanConj
    (n : Subgroup.normalizer (R.cartanSubgroup 𝔥 : Set R.zeroGroup)) :
    Continuous (R.cartanConj 𝔥 n) :=
  continuous_induced_rng.2 ((continuous_const.mul continuous_subtype_val).mul continuous_const)

theorem cartanConj_mul (n₀ n : Subgroup.normalizer (R.cartanSubgroup 𝔥 : Set R.zeroGroup))
    (h : R.cartanSubgroup 𝔥) :
    R.cartanConj 𝔥 (n₀ * n) h = R.cartanConj 𝔥 n (R.cartanConj 𝔥 n₀ h) :=
  Subtype.ext (by simp only [coe_cartanConj, Subgroup.coe_mul, mul_inv_rev]; group)

theorem cartanConj_one (h : R.cartanSubgroup 𝔥) : R.cartanConj 𝔥 1 h = h :=
  Subtype.ext (by simp)

variable (R) in
/-- The transport `n · β = β ∘ Ad(n)⁻¹` by an element of the normalizer. -/
def normalizerTransport (hI : R.IsInnerType) (hh : R.IsThetaStableCartan 𝔥)
    (n : Subgroup.normalizer (R.cartanSubgroup 𝔥 : Set R.zeroGroup)) (β : 𝔥 →ₗ[ℝ] ℂ) :
    𝔥 →ₗ[ℝ] ℂ :=
  R.cartanRootTransport (conjSubalgebra_eq_of_mem_normalizer hI hh n.2) β

section Transport

variable (hI : R.IsInnerType) (hh : R.IsThetaStableCartan 𝔥)

theorem normalizerTransport_injective
    (n : Subgroup.normalizer (R.cartanSubgroup 𝔥 : Set R.zeroGroup)) :
    Function.Injective (R.normalizerTransport hI hh n) :=
  cartanRootTransport_injective _

theorem normalizerTransport_mul (n₀ n : Subgroup.normalizer (R.cartanSubgroup 𝔥 : Set R.zeroGroup))
    (β : 𝔥 →ₗ[ℝ] ℂ) :
    R.normalizerTransport hI hh (n₀ * n) β =
      R.normalizerTransport hI hh n₀ (R.normalizerTransport hI hh n β) := by
  ext Y
  simp only [normalizerTransport, cartanRootTransport_apply]
  congr 1
  apply Subtype.ext
  simp only [coe_cartanAdjointInv, Subgroup.coe_mul, mul_inv_rev, map_mul,
    LinearEquiv.mul_apply]

theorem normalizerTransport_one (β : 𝔥 →ₗ[ℝ] ℂ) : R.normalizerTransport hI hh 1 β = β := by
  ext Y
  simp only [normalizerTransport, cartanRootTransport_apply]
  congr 1
  apply Subtype.ext
  simp only [coe_cartanAdjointInv, OneMemClass.coe_one, inv_one, map_one]
  rfl

/-- `ξ_{n · β}(h) = ξ_β(n⁻¹ h n)`. -/
theorem cartanRootCharacter_normalizerTransport
    (n : Subgroup.normalizer (R.cartanSubgroup 𝔥 : Set R.zeroGroup)) (β : 𝔥 →ₗ[ℝ] ℂ)
    (h : R.cartanSubgroup 𝔥) :
    R.cartanRootCharacter 𝔥 (R.normalizerTransport hI hh n β) h =
      R.cartanRootCharacter 𝔥 β (R.cartanConj 𝔥 n h) := by
  have hc : ((h : R.zeroGroup) : G) = ((n : R.zeroGroup) : G) *
      (((R.cartanConj 𝔥 n h : R.cartanSubgroup 𝔥) : R.zeroGroup) : G) *
      ((n : R.zeroGroup) : G)⁻¹ := by
    simp only [coe_cartanConj, Subgroup.coe_mul, Subgroup.coe_inv]
    group
  exact cartanRootCharacter_transport _ β _ h hc

theorem imaginaryRootSign_normalizerTransport
    (n : Subgroup.normalizer (R.cartanSubgroup 𝔥 : Set R.zeroGroup)) (β : 𝔥 →ₗ[ℝ] ℂ) :
    R.imaginaryRootSign 𝔥 (R.normalizerTransport hI hh n β) = R.imaginaryRootSign 𝔥 β := by
  simp only [imaginaryRootSign, normalizerTransport, isImaginaryCartanRoot_transport_iff]

theorem isCartanPositiveSystem_image_normalizerTransport {P : Finset (𝔥 →ₗ[ℝ] ℂ)}
    (hP : R.IsCartanPositiveSystem 𝔥 P)
    (n : Subgroup.normalizer (R.cartanSubgroup 𝔥 : Set R.zeroGroup)) :
    R.IsCartanPositiveSystem 𝔥 (P.image (R.normalizerTransport hI hh n)) :=
  isCartanPositiveSystem_image_transport _ hP

theorem image_normalizerTransport_mul (P : Finset (𝔥 →ₗ[ℝ] ℂ))
    (n₀ n : Subgroup.normalizer (R.cartanSubgroup 𝔥 : Set R.zeroGroup)) :
    P.image (R.normalizerTransport hI hh (n₀ * n)) =
      (P.image (R.normalizerTransport hI hh n)).image (R.normalizerTransport hI hh n₀) := by
  rw [Finset.image_image]
  congr 1
  funext β
  exact normalizerTransport_mul hI hh n₀ n β

theorem image_normalizerTransport_one (P : Finset (𝔥 →ₗ[ℝ] ℂ)) :
    P.image (R.normalizerTransport hI hh 1) = P := by
  have : R.normalizerTransport hI hh 1 = id := funext (normalizerTransport_one hI hh)
  rw [this, Finset.image_id]

theorem isConjugatePositiveSystem_iff_eq_image_normalizerTransport
    (n : Subgroup.normalizer (R.cartanSubgroup 𝔥 : Set R.zeroGroup))
    (P P' : Finset (𝔥 →ₗ[ℝ] ℂ)) :
    R.IsConjugatePositiveSystem 𝔥 (n : R.zeroGroup) P P' ↔
      P' = P.image (R.normalizerTransport hI hh n) :=
  isConjugatePositiveSystem_iff_eq_image _ P P'

/-- Products over `n · Q' \ n · Q` are products over `Q' \ Q` of the transported function. -/
theorem prod_image_sdiff_normalizerTransport {M : Type*} [CommMonoid M]
    (n : Subgroup.normalizer (R.cartanSubgroup 𝔥 : Set R.zeroGroup))
    (Q Q' : Finset (𝔥 →ₗ[ℝ] ℂ)) (f : (𝔥 →ₗ[ℝ] ℂ) → M) :
    ∏ β ∈ Q'.image (R.normalizerTransport hI hh n) \ Q.image (R.normalizerTransport hI hh n),
        f β =
      ∏ β ∈ Q' \ Q, f (R.normalizerTransport hI hh n β) := by
  rw [← Finset.image_sdiff _ _ (normalizerTransport_injective hI hh n),
    Finset.prod_image fun x _ y _ h => normalizerTransport_injective hI hh n h]

/-- **Multiplicativity of the imaginary signature**:
`ε_I(P, n₀ n · P) = ε_I(P, n₀ · P) ε_I(P, n · P)`. -/
theorem imaginarySignature_image_mul {P : Finset (𝔥 →ₗ[ℝ] ℂ)}
    (hP : R.IsCartanPositiveSystem 𝔥 P)
    (n₀ n : Subgroup.normalizer (R.cartanSubgroup 𝔥 : Set R.zeroGroup)) :
    R.imaginarySignature 𝔥 P (P.image (R.normalizerTransport hI hh (n₀ * n))) =
      R.imaginarySignature 𝔥 P (P.image (R.normalizerTransport hI hh n₀)) *
        R.imaginarySignature 𝔥 P (P.image (R.normalizerTransport hI hh n)) := by
  have h₀ := isCartanPositiveSystem_image_normalizerTransport hI hh hP n₀
  have h₁ := isCartanPositiveSystem_image_normalizerTransport hI hh hP n
  have h₀₁ := isCartanPositiveSystem_image_normalizerTransport hI hh hP (n₀ * n)
  simp only [imaginarySignature_eq_prod]
  rw [← prod_sdiff_mul_prod_sdiff hP hP h₀ h₀₁ _ (imaginaryRootSign_neg hP),
    image_normalizerTransport_mul hI hh P n₀ n,
    prod_image_sdiff_normalizerTransport hI hh n₀ P (P.image (R.normalizerTransport hI hh n))]
  simp only [imaginaryRootSign_normalizerTransport, Units.val_mul]

/-! ### The Weyl translate on the ρ-cover -/

variable (R 𝔥) in
/-- The factor `ξ_{ρ'−ρ} = ∏_{α ∈ P' \ P} ξ_α`. -/
def rhoShiftCharacter (P P' : Finset (𝔥 →ₗ[ℝ] ℂ)) : R.cartanSubgroup 𝔥 →* ℂˣ :=
  ∏ α ∈ P' \ P, R.cartanRootCharacter 𝔥 α

omit hI hh in
theorem rhoShiftCharacter_apply (P P' : Finset (𝔥 →ₗ[ℝ] ℂ)) (h : R.cartanSubgroup 𝔥) :
    R.rhoShiftCharacter 𝔥 P P' h = ∏ α ∈ P' \ P, R.cartanRootCharacter 𝔥 α h :=
  MonoidHom.finsetProd_apply _ _ _

omit hI hh in
theorem rhoSquareCharacter_apply (P : Finset (𝔥 →ₗ[ℝ] ℂ)) (h : R.cartanSubgroup 𝔥) :
    R.rhoSquareCharacter 𝔥 P h = ∏ α ∈ P, R.cartanRootCharacter 𝔥 α h :=
  MonoidHom.finsetProd_apply _ _ _

omit hI hh in
theorem continuous_rhoShiftCharacter (P P' : Finset (𝔥 →ₗ[ℝ] ℂ)) :
    Continuous (R.rhoShiftCharacter 𝔥 P P') := by
  have : (R.rhoShiftCharacter 𝔥 P P' : R.cartanSubgroup 𝔥 → ℂˣ) =
      fun h => ∏ α ∈ P' \ P, R.cartanRootCharacter 𝔥 α h :=
    funext (rhoShiftCharacter_apply P P')
  rw [this]
  exact continuous_finsetProd _ fun α _ => R.continuous_cartanRootCharacter 𝔥 α

variable (R 𝔥) in
/-- `(h, z) ↦ (n⁻¹ h n, z ξ_{ρ'−ρ}(h))` on `B × ℂˣ`. -/
def weylConjHom (n : Subgroup.normalizer (R.cartanSubgroup 𝔥 : Set R.zeroGroup))
    (P P' : Finset (𝔥 →ₗ[ℝ] ℂ)) : R.cartanSubgroup 𝔥 × ℂˣ →* R.cartanSubgroup 𝔥 × ℂˣ :=
  ((R.cartanConj 𝔥 n).comp (MonoidHom.fst _ _)).prod
    (MonoidHom.snd _ _ * (R.rhoShiftCharacter 𝔥 P P').comp (MonoidHom.fst _ _))

omit hI hh in
@[simp] theorem weylConjHom_apply
    (n : Subgroup.normalizer (R.cartanSubgroup 𝔥 : Set R.zeroGroup))
    (P P' : Finset (𝔥 →ₗ[ℝ] ℂ)) (x : R.cartanSubgroup 𝔥 × ℂˣ) :
    R.weylConjHom 𝔥 n P P' x = (R.cartanConj 𝔥 n x.1, x.2 * R.rhoShiftCharacter 𝔥 P P' x.1) :=
  rfl

omit hI hh in
theorem continuous_weylConjHom
    (n : Subgroup.normalizer (R.cartanSubgroup 𝔥 : Set R.zeroGroup))
    (P P' : Finset (𝔥 →ₗ[ℝ] ℂ)) : Continuous (R.weylConjHom 𝔥 n P P') :=
  ((continuous_cartanConj n).comp continuous_fst).prodMk
    (continuous_snd.mul ((continuous_rhoShiftCharacter P P').comp continuous_fst))

theorem weylConjHom_mem_rhoCover {P : Finset (𝔥 →ₗ[ℝ] ℂ)} (hP : R.IsCartanPositiveSystem 𝔥 P)
    (n : Subgroup.normalizer (R.cartanSubgroup 𝔥 : Set R.zeroGroup))
    {x : R.cartanSubgroup 𝔥 × ℂˣ} (hx : x ∈ R.rhoCover 𝔥 P) :
    R.weylConjHom 𝔥 n P (P.image (R.normalizerTransport hI hh n)) x ∈ R.rhoCover 𝔥 P := by
  have hP' := isCartanPositiveSystem_image_normalizerTransport hI hh hP n
  have hf : ∀ α ∈ P, (fun β => R.cartanRootCharacter 𝔥 β x.1) (-α) =
      ((fun β => R.cartanRootCharacter 𝔥 β x.1) α)⁻¹ := fun α _ =>
    cartanRootCharacter_neg (daggerLie_mem_of_isThetaStableCartan hh) α x.1
  rw [mem_rhoCover] at hx ⊢
  rw [weylConjHom_apply, rhoSquareCharacter_apply, rhoShiftCharacter_apply, mul_pow, hx,
    rhoSquareCharacter_apply, prod_mul_prod_sdiff_sq hP hP hP' _ hf,
    Finset.prod_image fun a _ b _ h => normalizerTransport_injective hI hh n h]
  exact Finset.prod_congr rfl fun β _ => cartanRootCharacter_normalizerTransport hI hh n β x.1

/-- **The Weyl endomorphism of the ρ-cover** `(h, z) ↦ (n⁻¹ h n, z ξ_{ρ'−ρ}(h))`, `P' = n · P`. -/
def rhoCoverWeylHom {P : Finset (𝔥 →ₗ[ℝ] ℂ)} (hP : R.IsCartanPositiveSystem 𝔥 P)
    (n : Subgroup.normalizer (R.cartanSubgroup 𝔥 : Set R.zeroGroup)) :
    R.rhoCover 𝔥 P →* R.rhoCover 𝔥 P :=
  ((R.weylConjHom 𝔥 n P (P.image (R.normalizerTransport hI hh n))).comp
    (R.rhoCover 𝔥 P).subtype).codRestrict _ fun x => weylConjHom_mem_rhoCover hI hh hP n x.2

theorem coe_rhoCoverWeylHom {P : Finset (𝔥 →ₗ[ℝ] ℂ)} (hP : R.IsCartanPositiveSystem 𝔥 P)
    (n : Subgroup.normalizer (R.cartanSubgroup 𝔥 : Set R.zeroGroup)) (x : R.rhoCover 𝔥 P) :
    ((rhoCoverWeylHom hI hh hP n x : R.rhoCover 𝔥 P) : R.cartanSubgroup 𝔥 × ℂˣ) =
      R.weylConjHom 𝔥 n P (P.image (R.normalizerTransport hI hh n)) x :=
  rfl

theorem continuous_rhoCoverWeylHom {P : Finset (𝔥 →ₗ[ℝ] ℂ)} (hP : R.IsCartanPositiveSystem 𝔥 P)
    (n : Subgroup.normalizer (R.cartanSubgroup 𝔥 : Set R.zeroGroup)) :
    Continuous (rhoCoverWeylHom hI hh hP n) :=
  continuous_induced_rng.2 ((continuous_weylConjHom n P _).comp continuous_subtype_val)

omit hI hh in
theorem rhoCover_ext {P : Finset (𝔥 →ₗ[ℝ] ℂ)} {x y : R.rhoCover 𝔥 P}
    (h₁ : (((x : R.cartanSubgroup 𝔥 × ℂˣ).1 : R.cartanSubgroup 𝔥) : R.zeroGroup) =
      ((y : R.cartanSubgroup 𝔥 × ℂˣ).1 : R.zeroGroup))
    (h₂ : (((x : R.cartanSubgroup 𝔥 × ℂˣ).2 : ℂˣ) : ℂ) = ((y : R.cartanSubgroup 𝔥 × ℂˣ).2 : ℂ)) :
    x = y :=
  Subtype.ext (Prod.ext (Subtype.ext h₁) (Units.ext h₂))

/-- **The Weyl translate is composition with `rhoCoverWeylHom`**. -/
theorem rhoCoverWeylTranslate_eq {P : Finset (𝔥 →ₗ[ℝ] ℂ)} (hP : R.IsCartanPositiveSystem 𝔥 P)
    (n : Subgroup.normalizer (R.cartanSubgroup 𝔥 : Set R.zeroGroup)) {P' : Finset (𝔥 →ₗ[ℝ] ℂ)}
    (hP' : R.IsConjugatePositiveSystem 𝔥 (n : R.zeroGroup) P P') (F : R.rhoCover 𝔥 P → ℂ)
    (x : R.rhoCover 𝔥 P) :
    R.rhoCoverWeylTranslate 𝔥 (n : R.zeroGroup) P P' F x = F (rhoCoverWeylHom hI hh hP n x) := by
  rw [isConjugatePositiveSystem_iff_eq_image_normalizerTransport hI hh] at hP'
  subst hP'
  have hW : ((((rhoCoverWeylHom hI hh hP n x : R.rhoCover 𝔥 P) :
        R.cartanSubgroup 𝔥 × ℂˣ).1 : R.zeroGroup),
        ((((rhoCoverWeylHom hI hh hP n x : R.rhoCover 𝔥 P) :
          R.cartanSubgroup 𝔥 × ℂˣ).2 : ℂˣ) : ℂ)) =
      ((n : R.zeroGroup)⁻¹ * ((x : R.cartanSubgroup 𝔥 × ℂˣ).1 : R.zeroGroup) * n,
        (((R.rhoCoverTransfer 𝔥 P (P.image (R.normalizerTransport hI hh n))
          (x : R.cartanSubgroup 𝔥 × ℂˣ)).2 : ℂˣ) : ℂ)) := by
    rw [coe_rhoCoverWeylHom, weylConjHom_apply, rhoShiftCharacter_apply]
    rfl
  have hex : ∃ y : R.rhoCover 𝔥 P,
      ((((y : R.cartanSubgroup 𝔥 × ℂˣ).1 : R.zeroGroup)),
        (((y : R.cartanSubgroup 𝔥 × ℂˣ).2 : ℂˣ) : ℂ)) =
      ((n : R.zeroGroup)⁻¹ * ((x : R.cartanSubgroup 𝔥 × ℂˣ).1 : R.zeroGroup) * n,
        (((R.rhoCoverTransfer 𝔥 P (P.image (R.normalizerTransport hI hh n))
          (x : R.cartanSubgroup 𝔥 × ℂˣ)).2 : ℂˣ) : ℂ)) := ⟨_, hW⟩
  unfold rhoCoverWeylTranslate rhoCoverExtend
  split_ifs with hp
  · congr 1
    have hc := hp.choose_spec.trans hW.symm
    exact rhoCover_ext (congrArg Prod.fst hc) (congrArg Prod.snd hc)
  · exact absurd hex hp

/-- **Composition of Weyl endomorphisms**: `rhoCoverWeylHom (n₀ n) = rhoCoverWeylHom n ∘
rhoCoverWeylHom n₀`, so that `(n₀ n) · F = n₀ · (n · F)`. -/
theorem rhoCoverWeylHom_mul {P : Finset (𝔥 →ₗ[ℝ] ℂ)} (hP : R.IsCartanPositiveSystem 𝔥 P)
    (n₀ n : Subgroup.normalizer (R.cartanSubgroup 𝔥 : Set R.zeroGroup)) (x : R.rhoCover 𝔥 P) :
    rhoCoverWeylHom hI hh hP (n₀ * n) x =
      rhoCoverWeylHom hI hh hP n (rhoCoverWeylHom hI hh hP n₀ x) := by
  have hf : ∀ h : R.cartanSubgroup 𝔥, ∀ α ∈ P,
      (fun β => R.cartanRootCharacter 𝔥 β h) (-α) =
        ((fun β => R.cartanRootCharacter 𝔥 β h) α)⁻¹ := fun h α _ =>
    cartanRootCharacter_neg (daggerLie_mem_of_isThetaStableCartan hh) α h
  have h₀ := isCartanPositiveSystem_image_normalizerTransport hI hh hP n₀
  have h₀₁ := isCartanPositiveSystem_image_normalizerTransport hI hh hP (n₀ * n)
  have key : ∀ h : R.cartanSubgroup 𝔥,
      R.rhoShiftCharacter 𝔥 P (P.image (R.normalizerTransport hI hh (n₀ * n))) h =
        R.rhoShiftCharacter 𝔥 P (P.image (R.normalizerTransport hI hh n₀)) h *
          R.rhoShiftCharacter 𝔥 P (P.image (R.normalizerTransport hI hh n))
            (R.cartanConj 𝔥 n₀ h) := by
    intro h
    simp only [rhoShiftCharacter_apply]
    rw [← prod_sdiff_mul_prod_sdiff hP hP h₀ h₀₁ _ (hf h),
      image_normalizerTransport_mul hI hh P n₀ n,
      prod_image_sdiff_normalizerTransport hI hh n₀ P (P.image (R.normalizerTransport hI hh n))]
    congr 1
    exact Finset.prod_congr rfl fun β _ => cartanRootCharacter_normalizerTransport hI hh n₀ β h
  apply rhoCover_ext
  · simp only [coe_rhoCoverWeylHom, weylConjHom_apply, cartanConj_mul]
  · simp only [coe_rhoCoverWeylHom, weylConjHom_apply, key, mul_assoc]

/-- `rhoCoverWeylHom 1` is the identity. -/
theorem rhoCoverWeylHom_one {P : Finset (𝔥 →ₗ[ℝ] ℂ)} (hP : R.IsCartanPositiveSystem 𝔥 P)
    (x : R.rhoCover 𝔥 P) : rhoCoverWeylHom hI hh hP 1 x = x := by
  apply rhoCover_ext
  · simp only [coe_rhoCoverWeylHom, weylConjHom_apply, cartanConj_one]
  · simp only [coe_rhoCoverWeylHom, weylConjHom_apply, rhoShiftCharacter_apply,
      image_normalizerTransport_one, Finset.sdiff_self, Finset.prod_empty, mul_one]

end Transport

end RealReductiveGroup

end Langlands.RealReductive
