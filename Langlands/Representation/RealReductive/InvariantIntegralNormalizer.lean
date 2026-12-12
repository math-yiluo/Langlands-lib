import Langlands.Representation.RealReductive.InvariantIntegralRegularityStatement
import Langlands.Representation.RealReductive.RhoCoverWeylTranslate
import Langlands.Representation.RealReductive.CartanWeylFinite
import Langlands.Representation.RealReductive.CartanRegularCurve
import Langlands.Representation.RealReductive.CartanSubgroupPolar
import Langlands.Representation.RealReductive.ZeroGroupHaar
import Langlands.Representation.RealReductive.InnerTypeConnectedProof
import Langlands.Analysis.Local.PeriodicQuotientAutomorphism
import Langlands.Representation.RealReductive.CartanRootAction
import Langlands.Representation.RealReductive.CartanRootCharacterDuality

set_option autoImplicit false

noncomputable section

open scoped TensorProduct

namespace Langlands.RealReductive

universe u v

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
  [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {R : RealReductiveGroup 𝔸 G}

namespace RealReductiveGroup

variable {𝔥 : LieSubalgebra ℝ R.lieAlgebra}

open Classical

/-! ### The imaginary signature -/

/-- For `g ∈ H`, `Ad(g)` is the identity on `𝔥`, so `g · P = P`. -/
theorem eq_of_isConjugatePositiveSystem_of_mem_cartanSubgroup {g : R.zeroGroup}
    (hg : g ∈ R.cartanSubgroup 𝔥) {P P' : Finset (𝔥 →ₗ[ℝ] ℂ)}
    (h : R.IsConjugatePositiveSystem 𝔥 g P P') : P' = P := by
  ext α
  rw [h α]
  constructor
  · rintro ⟨β, hβ, hαβ⟩
    have : α = β := LinearMap.ext fun Y => hαβ Y Y (R.mem_cartanSubgroup.mp hg Y Y.2).symm
    exact this ▸ hβ
  · intro hα
    refine ⟨α, hα, fun Y Y' hYY' => ?_⟩
    have : Y = Y' := Subtype.ext (hYY'.trans (R.mem_cartanSubgroup.mp hg Y' Y'.2))
    rw [this]

/-- The imaginary signature `ε_I(P, g · P)` is `1` for `g ∈ H`. -/
theorem imaginarySignature_eq_one_of_mem_cartanSubgroup {g : R.zeroGroup}
    (hg : g ∈ R.cartanSubgroup 𝔥) {P P' : Finset (𝔥 →ₗ[ℝ] ℂ)}
    (h : R.IsConjugatePositiveSystem 𝔥 g P P') : R.imaginarySignature 𝔥 P P' = 1 := by
  rw [eq_of_isConjugatePositiveSystem_of_mem_cartanSubgroup hg h, imaginarySignature,
    Finset.sdiff_self, Finset.filter_empty, Finset.card_empty, pow_zero]

/-- The extension by zero of `F` takes the value `F y` at the image of a point `y` of the
ρ-cover. -/
theorem rhoCoverExtend_coe (P : Finset (𝔥 →ₗ[ℝ] ℂ)) (F : R.rhoCover 𝔥 P → ℂ)
    (y : R.rhoCover 𝔥 P) :
    R.rhoCoverExtend 𝔥 P F (((y : R.cartanSubgroup 𝔥 × ℂˣ).1 : R.zeroGroup),
      (((y : R.cartanSubgroup 𝔥 × ℂˣ).2 : ℂˣ) : ℂ)) = F y := by
  have hex : ∃ x : R.rhoCover 𝔥 P,
      ((((x : R.cartanSubgroup 𝔥 × ℂˣ).1 : R.zeroGroup)),
        (((x : R.cartanSubgroup 𝔥 × ℂˣ).2 : ℂˣ) : ℂ)) =
      (((y : R.cartanSubgroup 𝔥 × ℂˣ).1 : R.zeroGroup),
        (((y : R.cartanSubgroup 𝔥 × ℂˣ).2 : ℂˣ) : ℂ)) := ⟨y, rfl⟩
  unfold rhoCoverExtend
  rw [dite_eq_left_of_eq_true (eq_true hex)]
  congr 1
  have hc := hex.choose_spec
  exact rhoCover_ext (congrArg Prod.fst hc) (congrArg Prod.snd hc)

section Normalizer

variable (hI : R.IsInnerType) (hh : R.IsThetaStableCartan 𝔥)
include hI hh

/-- **Independence of the positive system**: `ε_I(Q, n · Q) = ε_I(P, n · P)` for positive
systems `P`, `Q` and `n` in the normalizer of `H`. -/
theorem imaginarySignature_image_normalizerTransport_eq {P Q : Finset (𝔥 →ₗ[ℝ] ℂ)}
    (hP : R.IsCartanPositiveSystem 𝔥 P) (hQ : R.IsCartanPositiveSystem 𝔥 Q)
    (n : Subgroup.normalizer (R.cartanSubgroup 𝔥 : Set R.zeroGroup)) :
    R.imaginarySignature 𝔥 Q (Q.image (R.normalizerTransport hI hh n)) =
      R.imaginarySignature 𝔥 P (P.image (R.normalizerTransport hI hh n)) := by
  have hnP := isCartanPositiveSystem_image_normalizerTransport hI hh hP n
  have hnQ := isCartanPositiveSystem_image_normalizerTransport hI hh hQ n
  have hf := imaginaryRootSign_neg (R := R) (𝔥 := 𝔥) hP
  simp only [imaginarySignature_eq_prod]
  congr 1
  have h1 := prod_sdiff_mul_prod_sdiff hP hQ hP hnP (R.imaginaryRootSign 𝔥) hf
  have h2 := prod_sdiff_mul_prod_sdiff hP hQ hnP hnQ (R.imaginaryRootSign 𝔥) hf
  have h3 := prod_sdiff_mul_prod_sdiff hP hQ hP hQ (R.imaginaryRootSign 𝔥) hf
  have h4 : ∏ β ∈ Q.image (R.normalizerTransport hI hh n) \
      P.image (R.normalizerTransport hI hh n), R.imaginaryRootSign 𝔥 β =
      ∏ β ∈ Q \ P, R.imaginaryRootSign 𝔥 β := by
    rw [prod_image_sdiff_normalizerTransport hI hh n P Q]
    simp only [imaginaryRootSign_normalizerTransport]
  rw [Finset.sdiff_self, Finset.prod_empty] at h3
  rw [← h2, ← h1, h4]
  calc (∏ β ∈ P \ Q, R.imaginaryRootSign 𝔥 β) *
        (∏ β ∈ P.image (R.normalizerTransport hI hh n) \ P, R.imaginaryRootSign 𝔥 β) *
        ∏ β ∈ Q \ P, R.imaginaryRootSign 𝔥 β
      = ((∏ β ∈ P \ Q, R.imaginaryRootSign 𝔥 β) * ∏ β ∈ Q \ P, R.imaginaryRootSign 𝔥 β) *
        ∏ β ∈ P.image (R.normalizerTransport hI hh n) \ P, R.imaginaryRootSign 𝔥 β := by
        exact mul_right_comm _ _ _
    _ = _ := by rw [h3, one_mul]

/-! ### Transport of the invariant integral by the normalizer -/

theorem isRealCartanRoot_normalizerTransport_iff
    (n : Subgroup.normalizer (R.cartanSubgroup 𝔥 : Set R.zeroGroup)) (β : 𝔥 →ₗ[ℝ] ℂ) :
    R.IsRealCartanRoot 𝔥 (R.normalizerTransport hI hh n β) ↔ R.IsRealCartanRoot 𝔥 β := by
  unfold IsRealCartanRoot normalizerTransport
  rw [isCartanRoot_transport_iff]
  refine and_congr_right fun _ => ⟨fun h Y => ?_, fun h Y => ?_⟩
  · rw [← cartanRootTransport_apply_cartanAdjoint _ β Y]
    exact h _
  · rw [cartanRootTransport_apply]
    exact h _

/-- `(n⁻¹ h n, z)` lies in the ρ-cover of `P` exactly when `(h, z)` lies in the ρ-cover of
`n · P`. -/
theorem cartanConj_mem_rhoCover_iff
    (n : Subgroup.normalizer (R.cartanSubgroup 𝔥 : Set R.zeroGroup)) (P : Finset (𝔥 →ₗ[ℝ] ℂ))
    (x : R.cartanSubgroup 𝔥 × ℂˣ) :
    (R.cartanConj 𝔥 n x.1, x.2) ∈ R.rhoCover 𝔥 P ↔
      x ∈ R.rhoCover 𝔥 (P.image (R.normalizerTransport hI hh n)) := by
  simp only [mem_rhoCover]
  rw [rhoSquareCharacter_apply, rhoSquareCharacter_apply,
    Finset.prod_image fun a _ b _ h => normalizerTransport_injective hI hh n h]
  simp only [cartanRootCharacter_normalizerTransport]

/-- `ε_R^{n · P}(h) = ε_R^P(n⁻¹ h n)`. -/
theorem realRootSign_image_normalizerTransport
    (n : Subgroup.normalizer (R.cartanSubgroup 𝔥 : Set R.zeroGroup)) (P : Finset (𝔥 →ₗ[ℝ] ℂ))
    (h : R.cartanSubgroup 𝔥) :
    R.realRootSign 𝔥 (P.image (R.normalizerTransport hI hh n)) h =
      R.realRootSign 𝔥 P (R.cartanConj 𝔥 n h) := by
  unfold realRootSign
  rw [Finset.filter_image, Finset.prod_image fun a _ b _ h => normalizerTransport_injective hI hh n h]
  simp only [isRealCartanRoot_normalizerTransport_iff, cartanRootCharacter_normalizerTransport]

/-- `Δ^P(n⁻¹ h n, z) = Δ^{n · P}(h, z)`. -/
theorem weylDenominator_cartanConj
    (n : Subgroup.normalizer (R.cartanSubgroup 𝔥 : Set R.zeroGroup)) (P : Finset (𝔥 →ₗ[ℝ] ℂ))
    (x : R.rhoCover 𝔥 (P.image (R.normalizerTransport hI hh n))) (y : R.rhoCover 𝔥 P)
    (hy : (y : R.cartanSubgroup 𝔥 × ℂˣ) =
      (R.cartanConj 𝔥 n (x : R.cartanSubgroup 𝔥 × ℂˣ).1, (x : R.cartanSubgroup 𝔥 × ℂˣ).2)) :
    R.weylDenominator 𝔥 P y = R.weylDenominator 𝔥 (P.image (R.normalizerTransport hI hh n)) x := by
  unfold weylDenominator
  rw [hy, Finset.prod_image fun a _ b _ h => normalizerTransport_injective hI hh n h]
  simp only [cartanRootCharacter_normalizerTransport]

end Normalizer

/-! ### Invariance of the orbital integral under the normalizer -/

section OrbitalIntegral

open MeasureTheory MeasureTheory.Measure Langlands.QuotientIntegration

/-- Conjugation `x ↦ n x n⁻¹` as a continuous automorphism of `⁰G`. -/
def zeroGroupConj (n : R.zeroGroup) : R.zeroGroup ≃ₜ* R.zeroGroup where
  toFun x := n * x * n⁻¹
  invFun x := n⁻¹ * x * n
  left_inv x := by group
  right_inv x := by group
  map_mul' x y := by group
  continuous_toFun := (continuous_const.mul continuous_id).mul continuous_const
  continuous_invFun := (continuous_const.mul continuous_id).mul continuous_const

/-- **The orbital integral is invariant under the normalizer**:
`∫ f(x⁻¹ (n⁻¹ h n) x) dν(H x) = ∫ f(x⁻¹ h x) dν(H x)` for `h ∈ H` and `n` normalizing `H`. The
map `H x ↦ H n x` of `H\⁰G` is the composite of the map induced by conjugation by `n`, whose
Haar moduli on `⁰G` (unimodular) and on `H` (a power of `n` lies in the abelian group `H`) are
`1`, and of the right translation by `n`. -/
theorem cartanOrbitalIntegral_normalizer_invariant (hR : R.IsConnectedRealPoints)
    (hh : R.IsThetaStableCartan 𝔥) (μ : Measure R.zeroGroup) [μ.IsHaarMeasure]
    (μH : Measure (R.cartanSubgroup 𝔥)) [μH.IsHaarMeasure] [IsMulRightInvariant μH]
    (ν : Measure (LeftQuotient (R.cartanSubgroup 𝔥)))
    (hc : IsCompatible (R.cartanSubgroup 𝔥) μ μH ν)
    (n : Subgroup.normalizer (R.cartanSubgroup 𝔥 : Set R.zeroGroup)) (h : R.cartanSubgroup 𝔥)
    (f : R.zeroGroup → ℂ) :
    cartanOrbitalIntegral 𝔥 ν (((R.cartanConj 𝔥 n h : R.cartanSubgroup 𝔥) : R.zeroGroup)) f =
      cartanOrbitalIntegral 𝔥 ν (h : R.zeroGroup) f := by
  let H := R.cartanSubgroup 𝔥
  have hI : R.IsInnerType := connectedRealPointsInnerType _ _ R hR
  have : LocallyCompactSpace R.zeroGroup := R.locallyCompactSpace_zeroGroup
  have : SecondCountableTopology R.zeroGroup := R.secondCountableTopology_zeroGroup
  have : T2Space G := R.t2Space
  have hHc : IsClosed (H : Set R.zeroGroup) := R.isClosed_cartanSubgroup 𝔥
  have : LocallyCompactSpace H := hHc.locallyCompactSpace
  have : SecondCountableTopology H :=
    TopologicalSpace.Subtype.secondCountableTopology (H : Set R.zeroGroup)
  have : IsMulRightInvariant μ := R.isMulRightInvariant_zeroGroup_haar hI μ
  have hcomm : ∀ x ∈ H, ∀ y ∈ H, x * y = y * x := fun x hx y hy =>
    (R.commute_of_mem_cartanSubgroup hR hh.1 hx hy).eq
  let α := zeroGroupConj (n : R.zeroGroup)
  have hα : ∀ x : R.zeroGroup, α x ∈ H ↔ x ∈ H := fun x =>
    (Subgroup.mem_normalizer_iff.1 n.2 x).symm
  -- the Haar modulus of conjugation on `⁰G` is `1`
  have hδG : mulEquivHaarChar α = 1 := by
    have hfun : (α : R.zeroGroup → R.zeroGroup) =
        (fun x => x * (n : R.zeroGroup)⁻¹) ∘ (fun x => (n : R.zeroGroup) * x) := rfl
    have hmap : μ.map α = μ := by
      rw [hfun, ← Measure.map_map (measurable_mul_const _) (measurable_const_mul _),
        map_mul_left_eq_self, map_mul_right_eq_self]
    have key : ∀ (ρ : Measure R.zeroGroup) [ρ.IsHaarMeasure], ρ = μ → haarScalarFactor μ ρ = 1 := by
      intro ρ _ hρ
      subst hρ
      exact haarScalarFactor_self _
    rw [mulEquivHaarChar_eq μ α]
    exact key _ hmap
  -- the Haar modulus of conjugation on `H` is `1`
  let β := subgroupAutomorphism H α hα
  have hfin : Finite (R.cartanWeylGroup 𝔥) := R.finite_cartanWeylGroup_of_thetaStable hI hh
  let w : R.cartanWeylGroup 𝔥 := QuotientGroup.mk n
  have hk : 0 < orderOf w := orderOf_pos w
  have hnk : ((n : R.zeroGroup) ^ orderOf w) ∈ H := by
    have h1 : w ^ orderOf w = 1 := pow_orderOf_eq_one w
    rw [← QuotientGroup.mk_pow, QuotientGroup.eq_one_iff, Subgroup.mem_subgroupOf] at h1
    simpa using h1
  have hiter : ∀ (m : ℕ) (x : H), (((⇑β)^[m] x : H) : R.zeroGroup) =
      (n : R.zeroGroup) ^ m * x * ((n : R.zeroGroup) ^ m)⁻¹ := by
    intro m x
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Function.iterate_succ_apply', subgroupAutomorphism_apply, ih]
      change (n : R.zeroGroup) * _ * (n : R.zeroGroup)⁻¹ = _
      group
  have hβ : ∀ x : H, (⇑β)^[orderOf w] x = x := fun x => Subtype.ext (by
    rw [hiter, hcomm _ hnk _ x.2, mul_assoc, mul_inv_cancel, mul_one])
  have hδH : mulEquivHaarChar β = 1 := mulEquivHaarChar_eq_one_of_iterate β hk.ne' hβ
  -- the induced map of `H\⁰G` preserves `ν`
  let αQ := quotientAutomorphism H α hα
  have hαQ : MeasurePreserving αQ ν ν := by
    refine ⟨αQ.continuous.measurable, ?_⟩
    rw [hc.map_quotientAutomorphism H hHc α hα]
    change (((mulEquivHaarChar β / mulEquivHaarChar α : NNReal)) : ENNReal) • ν = ν
    rw [hδG, hδH, div_one, ENNReal.coe_one, one_smul]
  let Φ : LeftQuotient H ≃ₜ LeftQuotient H := αQ.trans (rightTranslate H (n : R.zeroGroup))
  have hΦ : MeasurePreserving Φ ν ν := (hc.right_invariant (n : R.zeroGroup)).comp hαQ
  -- the integrands correspond under `Φ`
  have hH₁ : H ≤ Subgroup.centralizer {(h : R.zeroGroup)} := fun x hx => by
    rw [Subgroup.mem_centralizer_singleton_iff]
    exact (hcomm _ h.2 _ hx).symm
  have hH₂ : H ≤ Subgroup.centralizer
      {((R.cartanConj 𝔥 n h : R.cartanSubgroup 𝔥) : R.zeroGroup)} := fun x hx => by
    rw [Subgroup.mem_centralizer_singleton_iff]
    exact (hcomm _ (R.cartanConj 𝔥 n h).2 _ hx).symm
  have hfun : centralizingOrbitFunction H
      ((R.cartanConj 𝔥 n h : R.cartanSubgroup 𝔥) : R.zeroGroup) f =
      fun q => centralizingOrbitFunction H (h : R.zeroGroup) f (Φ q) := by
    funext q
    induction q using Quotient.inductionOn with
    | h x =>
      have hΦx : Φ (Quotient.mk _ x) = Quotient.mk _ ((n : R.zeroGroup) * x) := by
        change Quotient.mk _ (α x * (n : R.zeroGroup)) = _
        congr 1
        change (n : R.zeroGroup) * x * (n : R.zeroGroup)⁻¹ * n = _
        group
      rw [hΦx, centralizingOrbitFunction_mk hH₂, centralizingOrbitFunction_mk hH₁,
        coe_cartanConj]
      congr 1
      group
  unfold cartanOrbitalIntegral
  rw [hfun]
  exact hΦ.integral_comp' (f := Φ.toMeasurableEquiv) _

/-- **The invariant integral and the normalizer**: `F_f^P(n⁻¹ h n, z) = F_f^{n · P}(h, z)` for
`(h, z)` in the ρ-cover of `n · P`. -/
theorem rhoCoverExtend_invariantIntegral_cartanConj (hR : R.IsConnectedRealPoints)
    (hI : R.IsInnerType) (hh : R.IsThetaStableCartan 𝔥) (P : Finset (𝔥 →ₗ[ℝ] ℂ))
    (μ : Measure R.zeroGroup) [μ.IsHaarMeasure]
    (μH : Measure (R.cartanSubgroup 𝔥)) [μH.IsHaarMeasure] [IsMulRightInvariant μH]
    (ν : Measure (LeftQuotient (R.cartanSubgroup 𝔥)))
    (hc : IsCompatible (R.cartanSubgroup 𝔥) μ μH ν)
    (n : Subgroup.normalizer (R.cartanSubgroup 𝔥 : Set R.zeroGroup)) (f : R.zeroGroup → ℂ)
    (x : R.rhoCover 𝔥 (P.image (R.normalizerTransport hI hh n))) :
    R.rhoCoverExtend 𝔥 P (R.invariantIntegral 𝔥 P ν f)
        ((n : R.zeroGroup)⁻¹ * ((x : R.cartanSubgroup 𝔥 × ℂˣ).1 : R.zeroGroup) * n,
          (((x : R.cartanSubgroup 𝔥 × ℂˣ).2 : ℂˣ) : ℂ)) =
      R.invariantIntegral 𝔥 (P.image (R.normalizerTransport hI hh n)) ν f x := by
  let y : R.rhoCover 𝔥 P := ⟨(R.cartanConj 𝔥 n (x : R.cartanSubgroup 𝔥 × ℂˣ).1,
    (x : R.cartanSubgroup 𝔥 × ℂˣ).2), (cartanConj_mem_rhoCover_iff hI hh n P _).2 x.2⟩
  have hpt : ((n : R.zeroGroup)⁻¹ * ((x : R.cartanSubgroup 𝔥 × ℂˣ).1 : R.zeroGroup) * n,
      (((x : R.cartanSubgroup 𝔥 × ℂˣ).2 : ℂˣ) : ℂ)) =
      (((y : R.cartanSubgroup 𝔥 × ℂˣ).1 : R.zeroGroup),
        (((y : R.cartanSubgroup 𝔥 × ℂˣ).2 : ℂˣ) : ℂ)) := rfl
  rw [hpt, rhoCoverExtend_coe]
  unfold invariantIntegral
  rw [realRootSign_image_normalizerTransport hI hh, ← weylDenominator_cartanConj hI hh n P x y rfl,
    ← cartanOrbitalIntegral_normalizer_invariant hR hh μ μH ν hc n (x : R.cartanSubgroup 𝔥 × ℂˣ).1 f]

end OrbitalIntegral

/-! ### Comparison of two positive systems -/

section Transfer

/-- For a functional `α` with real values on `𝔥`, the real and imaginary parts `1 ⊗ A`,
`1 ⊗ B` of a vector `1 ⊗ A + i ⊗ B` of `𝔤_α` lie in `𝔤_α`. -/
theorem tmul_mem_cartanRootSpace_of_im_eq_zero {α : 𝔥 →ₗ[ℝ] ℂ} (hα : ∀ Y : 𝔥, (α Y).im = 0)
    {A B : R.lieAlgebra}
    (hX : (1 : ℂ) ⊗ₜ[ℝ] A + Complex.I ⊗ₜ[ℝ] B ∈ R.cartanRootSpace 𝔥 α) :
    (1 : ℂ) ⊗ₜ[ℝ] A ∈ R.cartanRootSpace 𝔥 α ∧ (1 : ℂ) ⊗ₜ[ℝ] B ∈ R.cartanRootSpace 𝔥 α := by
  have hαY : ∀ Y : 𝔥, α Y = ((α Y).re : ℂ) := fun Y => Complex.ext rfl (by simp [hα Y])
  have key : ∀ Y : 𝔥, ⁅(Y : R.lieAlgebra), A⁆ = (α Y).re • A ∧
      ⁅(Y : R.lieAlgebra), B⁆ = (α Y).re • B := by
    intro Y
    have he := (mem_cartanRootSpace (R := R) (𝔥 := 𝔥)).mp hX Y
    let Yc : R.complexLieAlgebra := (1 : ℂ) ⊗ₜ[ℝ] (Y : R.lieAlgebra)
    rw [lie_add Yc, LieAlgebra.ExtendScalars.bracket_tmul, LieAlgebra.ExtendScalars.bracket_tmul,
      one_mul, one_mul, smul_add, TensorProduct.smul_tmul', TensorProduct.smul_tmul',
      smul_eq_mul, smul_eq_mul, mul_one, hαY Y] at he
    constructor
    · simpa using congrArg (R.complexLieAlgebraCoefficient Complex.reLm) he
    · simpa using congrArg (R.complexLieAlgebraCoefficient Complex.imLm) he
  have hmem : ∀ W : R.lieAlgebra, (∀ Y : 𝔥, ⁅(Y : R.lieAlgebra), W⁆ = (α Y).re • W) →
      (1 : ℂ) ⊗ₜ[ℝ] W ∈ R.cartanRootSpace 𝔥 α := by
    intro W hW
    rw [mem_cartanRootSpace]
    intro Y
    rw [LieAlgebra.ExtendScalars.bracket_tmul, one_mul, hW Y]
    conv_rhs => rw [hαY Y]
    rw [← TensorProduct.smul_tmul, TensorProduct.smul_tmul', smul_eq_mul, mul_one,
      Complex.real_smul, mul_one]
  exact ⟨hmem A fun Y => (key Y).1, hmem B fun Y => (key Y).2⟩

/-- **The root character of a real root is real**: `ξ_α(h) ∈ ℝ` for a real root `α` and
`h ∈ H`, since the root space `𝔤_α` is one-dimensional and contains a nonzero vector `1 ⊗ W`
with `W ∈ 𝔤`, on which `Ad(h)` acts by `1 ⊗ Ad(h) W`. -/
theorem cartanRootCharacter_im_eq_zero (hh : R.IsThetaStableCartan 𝔥) {α : 𝔥 →ₗ[ℝ] ℂ}
    (hα : R.IsRealCartanRoot 𝔥 α) (h : R.cartanSubgroup 𝔥) :
    ((R.cartanRootCharacter 𝔥 α h : ℂˣ) : ℂ).im = 0 := by
  have hW : ∀ W : R.lieAlgebra, (1 : ℂ) ⊗ₜ[ℝ] W ∈ R.cartanRootSpace 𝔥 α → W ≠ 0 →
      ((R.cartanRootCharacter 𝔥 α h : ℂˣ) : ℂ).im = 0 := by
    intro W hW hW0
    have he := complexAdjoint_eq_cartanRootCharacter_smul hh hα.1 h hW
    rw [complexAdjoint_tmul, TensorProduct.smul_tmul', smul_eq_mul, mul_one] at he
    have he' := congrArg (R.complexLieAlgebraCoefficient Complex.imLm) he
    simp only [complexLieAlgebraCoefficient_tmul, Complex.imLm_coe, Complex.one_im,
      zero_smul] at he'
    exact (smul_eq_zero.1 he'.symm).resolve_right hW0
  obtain ⟨X, hX, hX0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hα.1.2
  obtain ⟨A, B, rfl⟩ := R.exists_eq_one_tmul_add_I_tmul X
  obtain ⟨hA, hB⟩ := tmul_mem_cartanRootSpace_of_im_eq_zero hα.2 hX
  by_cases hA0 : A = 0
  · subst hA0
    refine hW B hB fun hB0 => hX0 ?_
    rw [hB0, TensorProduct.tmul_zero, TensorProduct.tmul_zero, add_zero]
  · exact hW A hA hA0

theorem IsCartanPositiveSystem.isRealCartanRoot_neg_iff {P : Finset (𝔥 →ₗ[ℝ] ℂ)}
    (hP : R.IsCartanPositiveSystem 𝔥 P) {α : 𝔥 →ₗ[ℝ] ℂ} (hα : α ∈ P) :
    R.IsRealCartanRoot 𝔥 (-α) ↔ R.IsRealCartanRoot 𝔥 α := by
  have hr : R.IsCartanRoot 𝔥 α := hP.isCartanRoot hα
  have hr' : R.IsCartanRoot 𝔥 (-α) := (hP.1 (-α)).2 (Or.inr (by rwa [neg_neg]))
  simp only [IsRealCartanRoot, hr, hr', true_and, LinearMap.neg_apply, Complex.neg_im,
    neg_eq_zero]

/-- A real root is not imaginary. -/
theorem IsRealCartanRoot.not_isImaginaryCartanRoot {α : 𝔥 →ₗ[ℝ] ℂ}
    (hα : R.IsRealCartanRoot 𝔥 α) : ¬ R.IsImaginaryCartanRoot 𝔥 α := fun hi =>
  hα.1.1 (LinearMap.ext fun Y => Complex.ext (by simpa using hi.2 Y) (by simpa using hα.2 Y))

/-- Products over `P' \ P` are products over `P \ P'` of the negated argument, for positive
systems `P`, `P'`: `−(P \ P') = P' \ P`. -/
theorem prod_sdiff_eq_prod_sdiff_neg {M : Type*} [CommMonoid M] {P P' : Finset (𝔥 →ₗ[ℝ] ℂ)}
    (hP : R.IsCartanPositiveSystem 𝔥 P) (hP' : R.IsCartanPositiveSystem 𝔥 P')
    (g : (𝔥 →ₗ[ℝ] ℂ) → M) :
    ∏ β ∈ P' \ P, g β = ∏ α ∈ P \ P', g (-α) := by
  refine Finset.prod_nbij' (fun β => -β) (fun α => -α) ?_ ?_ ?_ ?_ ?_
  · intro β hβ
    simp only [Finset.mem_sdiff] at hβ ⊢
    exact ⟨(hP.neg_mem_iff (hP'.isCartanRoot hβ.1)).2 hβ.2, hP'.2.1 β hβ.1⟩
  · intro α hα
    simp only [Finset.mem_sdiff] at hα ⊢
    exact ⟨(hP'.neg_mem_iff (hP.isCartanRoot hα.1)).2 hα.2, hP.2.1 α hα.1⟩
  · intro β _
    exact neg_neg β
  · intro α _
    exact neg_neg α
  · intro β _
    rw [neg_neg]

theorem coe_sign_prod {ι : Type*} (s : Finset ι) (f : ι → ℝ) :
    (((SignType.sign (∏ i ∈ s, f i) : SignType) : ℝ) : ℂ) =
      ∏ i ∈ s, (((SignType.sign (f i) : SignType) : ℝ) : ℂ) := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s ha ih =>
    rw [Finset.prod_cons, Finset.prod_cons, sign_mul, SignType.coe_mul, Complex.ofReal_mul, ih]

theorem neg_one_pow_card_filter (S : Finset (𝔥 →ₗ[ℝ] ℂ)) (p : (𝔥 →ₗ[ℝ] ℂ) → Prop)
    [DecidablePred p] :
    ((-1 : ℂ) ^ (S.filter p).card) = ∏ β ∈ S, if p β then -1 else 1 := by
  rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const_one, mul_one]

/-- The real-root sign as a product of signs over the real roots. -/
theorem realRootSign_eq_prod (hh : R.IsThetaStableCartan 𝔥) (Q : Finset (𝔥 →ₗ[ℝ] ℂ))
    (h : R.cartanSubgroup 𝔥) :
    ((R.realRootSign 𝔥 Q h : ℝ) : ℂ) = ∏ α ∈ Q, if R.IsRealCartanRoot 𝔥 α then
      (((SignType.sign (1 - (((R.cartanRootCharacter 𝔥 α h)⁻¹ : ℂˣ) : ℂ)).re : SignType) :
        ℝ) : ℂ) else 1 := by
  rw [← Finset.prod_filter, realRootSign]
  have hre : ∀ α ∈ Q.filter (R.IsRealCartanRoot 𝔥),
      (1 - (((R.cartanRootCharacter 𝔥 α h)⁻¹ : ℂˣ) : ℂ)) =
        (((1 - (((R.cartanRootCharacter 𝔥 α h)⁻¹ : ℂˣ) : ℂ)).re : ℝ) : ℂ) := by
    intro α hα
    refine Complex.ext rfl ?_
    have := cartanRootCharacter_im_eq_zero hh (Finset.mem_filter.1 hα).2 h
    simp [Complex.inv_im, this]
  rw [Finset.prod_congr rfl hre, ← Complex.ofReal_prod, Complex.ofReal_re, coe_sign_prod]

/-- `1 − ξ_{−α}(h)⁻¹ = −ξ_α(h) (1 − ξ_α(h)⁻¹)`. -/
theorem one_sub_cartanRootCharacter_neg_inv (hh : R.IsThetaStableCartan 𝔥)
    (α : 𝔥 →ₗ[ℝ] ℂ) (h : R.cartanSubgroup 𝔥) :
    1 - (((R.cartanRootCharacter 𝔥 (-α) h)⁻¹ : ℂˣ) : ℂ) =
      -((R.cartanRootCharacter 𝔥 α h : ℂˣ) : ℂ) *
        (1 - (((R.cartanRootCharacter 𝔥 α h)⁻¹ : ℂˣ) : ℂ)) := by
  have hu := Units.mul_inv (R.cartanRootCharacter 𝔥 α h)
  rw [cartanRootCharacter_neg (daggerLie_mem_of_isThetaStableCartan hh), inv_inv]
  linear_combination (-1 : ℂ) * hu

/-- For a real root, `sign(1 − ξ_{−α}(h)⁻¹) = −sign ξ_α(h) · sign(1 − ξ_α(h)⁻¹)`. -/
theorem sign_one_sub_cartanRootCharacter_neg_inv (hh : R.IsThetaStableCartan 𝔥)
    {α : 𝔥 →ₗ[ℝ] ℂ} (hα : R.IsRealCartanRoot 𝔥 α) (h : R.cartanSubgroup 𝔥) :
    (((SignType.sign (1 - (((R.cartanRootCharacter 𝔥 (-α) h)⁻¹ : ℂˣ) : ℂ)).re : SignType) :
        ℝ) : ℂ) =
      -(((SignType.sign ((R.cartanRootCharacter 𝔥 α h : ℂˣ) : ℂ).re : SignType) : ℝ) : ℂ) *
        (((SignType.sign (1 - (((R.cartanRootCharacter 𝔥 α h)⁻¹ : ℂˣ) : ℂ)).re :
          SignType) : ℝ) : ℂ) := by
  have him := cartanRootCharacter_im_eq_zero hh hα h
  rw [one_sub_cartanRootCharacter_neg_inv hh, Complex.mul_re, Complex.neg_im, him, neg_zero,
    zero_mul, sub_zero, Complex.neg_re, sign_mul, Left.sign_neg, SignType.coe_mul,
    SignType.coe_neg, Complex.ofReal_mul, Complex.ofReal_neg, neg_mul]

/-- For a real root, `sign ξ_{−α}(h) = sign ξ_α(h)`. -/
theorem sign_cartanRootCharacter_neg (hh : R.IsThetaStableCartan 𝔥) (α : 𝔥 →ₗ[ℝ] ℂ)
    (h : R.cartanSubgroup 𝔥) :
    SignType.sign ((R.cartanRootCharacter 𝔥 (-α) h : ℂˣ) : ℂ).re =
      SignType.sign ((R.cartanRootCharacter 𝔥 α h : ℂˣ) : ℂ).re := by
  have hne : ((R.cartanRootCharacter 𝔥 α h : ℂˣ) : ℂ) ≠ 0 := Units.ne_zero _
  rw [cartanRootCharacter_neg (daggerLie_mem_of_isThetaStableCartan hh), Units.val_inv_eq_inv_val,
    Complex.inv_re, div_eq_mul_inv, sign_mul,
    sign_pos (inv_pos.2 (Complex.normSq_pos.2 hne)), mul_one]

/-- The algebra of the comparison of two positive systems: products over `P ∩ P'` and over
`P \ P'` of factors satisfying a pointwise identity. -/
theorem mul_prod_mul_mul_prod_eq {ι : Type*} {D : Finset ι} (C₁ C₂ : ℂ)
    (a b c e g k u v : ι → ℂ)
    (hα : ∀ α ∈ D, a α * b α = c α * (e α * g α) * (k α * (u α * v α))) :
    (C₁ * ∏ α ∈ D, a α) * (C₂ * ∏ α ∈ D, b α) =
      (∏ α ∈ D, c α) * ((∏ α ∈ D, e α) * ∏ α ∈ D, g α) *
        ((C₁ * ∏ α ∈ D, k α) * ((∏ α ∈ D, u α) * (C₂ * ∏ α ∈ D, v α))) := by
  have hD : (∏ α ∈ D, a α) * ∏ α ∈ D, b α =
      (∏ α ∈ D, c α) * ((∏ α ∈ D, e α) * ∏ α ∈ D, g α) *
        ((∏ α ∈ D, k α) * ((∏ α ∈ D, u α) * ∏ α ∈ D, v α)) := by
    simp only [← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl hα
  linear_combination (C₁ * C₂) * hD

/-- **Comparison of the invariant integrals of two positive systems** (Bouaziz 1994, §3.3,
(*), printed p. 581): `F_f^{P'}(x) = ε_I ε_{RC}(h) F_f^P(x')` for `x = (h, z)` in the ρ-cover
of `P'` and `x' = (h, z ∏_{α ∈ P \ P'} ξ_α(h))` the corresponding point of the ρ-cover of
`P`. -/
theorem invariantIntegral_eq_mul_rhoCoverTransfer (hh : R.IsThetaStableCartan 𝔥)
    {P P' : Finset (𝔥 →ₗ[ℝ] ℂ)}
    (hP : R.IsCartanPositiveSystem 𝔥 P) (hP' : R.IsCartanPositiveSystem 𝔥 P')
    (ν : MeasureTheory.Measure (Langlands.QuotientIntegration.LeftQuotient (R.cartanSubgroup 𝔥)))
    (f : R.zeroGroup → ℂ) (x : R.rhoCover 𝔥 P') :
    R.invariantIntegral 𝔥 P' ν f x =
      R.imaginarySignature 𝔥 P P' * R.realComplexSign 𝔥 P P' (x : R.cartanSubgroup 𝔥 × ℂˣ).1 *
        R.rhoCoverExtend 𝔥 P (R.invariantIntegral 𝔥 P ν f)
          (((R.rhoCoverTransfer 𝔥 P' P (x : R.cartanSubgroup 𝔥 × ℂˣ)).1 : R.zeroGroup),
            (((R.rhoCoverTransfer 𝔥 P' P (x : R.cartanSubgroup 𝔥 × ℂˣ)).2 : ℂˣ) : ℂ)) := by
  obtain ⟨⟨h, z⟩, hx⟩ := x
  have hf : ∀ α ∈ P, (fun β => R.cartanRootCharacter 𝔥 β h) (-α) =
      ((fun β => R.cartanRootCharacter 𝔥 β h) α)⁻¹ := fun α _ =>
    cartanRootCharacter_neg (daggerLie_mem_of_isThetaStableCartan hh) α h
  have hmem : R.rhoCoverTransfer 𝔥 P' P (h, z) ∈ R.rhoCover 𝔥 P := by
    rw [mem_rhoCover] at hx ⊢
    simp only [rhoCoverTransfer] at hx ⊢
    rw [mul_pow, hx, rhoSquareCharacter_apply, rhoSquareCharacter_apply,
      prod_mul_prod_sdiff_sq hP hP' hP _ hf]
  rw [show R.rhoCoverExtend 𝔥 P (R.invariantIntegral 𝔥 P ν f)
      (((R.rhoCoverTransfer 𝔥 P' P (h, z)).1 : R.zeroGroup),
        (((R.rhoCoverTransfer 𝔥 P' P (h, z)).2 : ℂˣ) : ℂ)) =
      R.invariantIntegral 𝔥 P ν f ⟨_, hmem⟩ from
    rhoCoverExtend_coe P (R.invariantIntegral 𝔥 P ν f) ⟨_, hmem⟩]
  unfold invariantIntegral weylDenominator
  dsimp only [rhoCoverTransfer]
  rw [Units.val_mul, Units.coe_prod]
  -- the comparison of the sign and denominator factors
  have key : ((R.realRootSign 𝔥 P' h : ℝ) : ℂ) *
      ∏ α ∈ P', (1 - (((R.cartanRootCharacter 𝔥 α h)⁻¹ : ℂˣ) : ℂ)) =
      R.imaginarySignature 𝔥 P P' * R.realComplexSign 𝔥 P P' h *
        (((R.realRootSign 𝔥 P h : ℝ) : ℂ) *
          ((∏ α ∈ P \ P', ((R.cartanRootCharacter 𝔥 α h : ℂˣ) : ℂ)) *
            ∏ α ∈ P, (1 - (((R.cartanRootCharacter 𝔥 α h)⁻¹ : ℂˣ) : ℂ)))) := by
    rw [realRootSign_eq_prod hh, realRootSign_eq_prod hh, imaginarySignature_eq_prod,
      Units.coe_prod, realComplexSign, neg_one_pow_card_filter, Finset.prod_filter,
      ← Finset.prod_inter_mul_prod_sdiff P' P, ← Finset.prod_inter_mul_prod_sdiff P' P,
      ← Finset.prod_inter_mul_prod_sdiff P P', ← Finset.prod_inter_mul_prod_sdiff P P',
      Finset.inter_comm P' P]
    simp only [prod_sdiff_eq_prod_sdiff_neg hP hP']
    refine mul_prod_mul_mul_prod_eq _ _ _ _ _ _ _ _ _ _ fun α hα => ?_
    have hαP := (Finset.mem_sdiff.1 hα).1
    have hι : R.imaginaryRootSign 𝔥 (-α) = R.imaginaryRootSign 𝔥 α := by
      simp only [imaginaryRootSign, hP.isImaginaryCartanRoot_neg_iff hαP]
    rw [hι]
    simp only [hP.isRealCartanRoot_neg_iff hαP, hP.isImaginaryCartanRoot_neg_iff hαP]
    by_cases hr : R.IsRealCartanRoot 𝔥 α
    · have hi := hr.not_isImaginaryCartanRoot
      simp only [hr, hi, imaginaryRootSign, not_true_eq_false, not_false_eq_true, false_and,
        ↓reduceIte, Units.val_one]
      rw [sign_one_sub_cartanRootCharacter_neg_inv hh hr h, sign_cartanRootCharacter_neg hh α h,
        one_sub_cartanRootCharacter_neg_inv hh α h]
      ring
    · by_cases hi : R.IsImaginaryCartanRoot 𝔥 α
      · simp only [hr, hi, imaginaryRootSign, not_true_eq_false, not_false_eq_true, and_false,
          ↓reduceIte, Units.val_neg, Units.val_one]
        rw [one_sub_cartanRootCharacter_neg_inv hh α h]
        ring
      · simp only [hr, hi, imaginaryRootSign, not_false_eq_true, and_self, ↓reduceIte,
          Units.val_one]
        rw [one_sub_cartanRootCharacter_neg_inv hh α h]
        ring
  linear_combination ((z : ℂ) * cartanOrbitalIntegral 𝔥 ν (h : R.zeroGroup) f) * key

end Transfer

/-! ### The algebraic clauses of (c) -/

section Clauses

open MeasureTheory MeasureTheory.Measure Langlands.QuotientIntegration

/-- **The algebraic clauses of (c)** of `InvariantIntegralRegularityStatement`, in the form in
which the statement writes them (Bouaziz 1994, §3.3, (*), printed p. 581): the imaginary
signature is `1` on `H`; for `g` in the normalizer of `H` and `P' = g · P`, the imaginary
signature does not depend on `P`, `F_f^P(g⁻¹ h g, z) = F_f^{P'}(h, z)`, and
`F_f^{P'}(x) = ε_I ε_{RC}(h) F_f^P(x')`. -/
theorem invariantIntegral_normalizer_clauses (hR : R.IsConnectedRealPoints)
    (hh : R.IsThetaStableCartan 𝔥) {P : Finset (𝔥 →ₗ[ℝ] ℂ)}
    (hP : R.IsCartanPositiveSystem 𝔥 P) (d : R.IwasawaCoordinates)
    (μ : Measure R.zeroGroup) [μ.IsHaarMeasure]
    (μH : Measure (R.cartanSubgroup 𝔥)) [μH.IsHaarMeasure] [IsMulRightInvariant μH]
    (ν : Measure (LeftQuotient (R.cartanSubgroup 𝔥)))
    (hc : IsCompatible (R.cartanSubgroup 𝔥) μ μH ν) :
    (∀ g : R.zeroGroup, g ∈ R.cartanSubgroup 𝔥 →
        ∀ P' : Finset (𝔥 →ₗ[ℝ] ℂ), R.IsConjugatePositiveSystem 𝔥 g P P' →
          R.imaginarySignature 𝔥 P P' = 1) ∧
      (∀ g : R.zeroGroup, g ∈ Subgroup.normalizer (R.cartanSubgroup 𝔥 : Set R.zeroGroup) →
        ∀ P' : Finset (𝔥 →ₗ[ℝ] ℂ), R.IsConjugatePositiveSystem 𝔥 g P P' →
          (∀ Q Q' : Finset (𝔥 →ₗ[ℝ] ℂ), R.IsCartanPositiveSystem 𝔥 Q →
            R.IsConjugatePositiveSystem 𝔥 g Q Q' →
              R.imaginarySignature 𝔥 Q Q' = R.imaginarySignature 𝔥 P P') ∧
          ∀ f : R.zeroGroup → ℂ, R.schwartzSpace d f → ∀ x : R.rhoCover 𝔥 P',
            R.rhoCoverExtend 𝔥 P (R.invariantIntegral 𝔥 P ν f)
                (g⁻¹ * ((x : R.cartanSubgroup 𝔥 × ℂˣ).1 : R.zeroGroup) * g,
                  (((x : R.cartanSubgroup 𝔥 × ℂˣ).2 : ℂˣ) : ℂ)) =
              R.invariantIntegral 𝔥 P' ν f x ∧
            R.invariantIntegral 𝔥 P' ν f x =
              R.imaginarySignature 𝔥 P P' *
                R.realComplexSign 𝔥 P P' (x : R.cartanSubgroup 𝔥 × ℂˣ).1 *
                R.rhoCoverExtend 𝔥 P (R.invariantIntegral 𝔥 P ν f)
                  (((R.rhoCoverTransfer 𝔥 P' P (x : R.cartanSubgroup 𝔥 × ℂˣ)).1 :
                      R.zeroGroup),
                    (((R.rhoCoverTransfer 𝔥 P' P (x : R.cartanSubgroup 𝔥 × ℂˣ)).2 : ℂˣ) :
                      ℂ))) := by
  refine ⟨fun g hg P' h => imaginarySignature_eq_one_of_mem_cartanSubgroup hg h, ?_⟩
  intro g hg P' hgP
  have hI : R.IsInnerType := connectedRealPointsInnerType _ _ R hR
  let n : Subgroup.normalizer (R.cartanSubgroup 𝔥 : Set R.zeroGroup) := ⟨g, hg⟩
  have hP'eq := (isConjugatePositiveSystem_iff_eq_image_normalizerTransport hI hh n P P').1 hgP
  subst hP'eq
  refine ⟨fun Q Q' hQ hgQ => ?_, fun f _ x => ⟨?_, ?_⟩⟩
  · rw [(isConjugatePositiveSystem_iff_eq_image_normalizerTransport hI hh n Q Q').1 hgQ]
    exact imaginarySignature_image_normalizerTransport_eq hI hh hP hQ n
  · exact rhoCoverExtend_invariantIntegral_cartanConj hR hI hh P μ μH ν hc n f x
  · exact invariantIntegral_eq_mul_rhoCoverTransfer hh hP
      (isCartanPositiveSystem_image_normalizerTransport hI hh hP n) ν f x

end Clauses

end RealReductiveGroup

end Langlands.RealReductive
