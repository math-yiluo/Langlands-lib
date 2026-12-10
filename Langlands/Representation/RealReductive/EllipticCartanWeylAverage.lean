import Langlands.Representation.RealReductive.CartanSubgroupProof
import Langlands.Representation.RealReductive.CartanWeylFinite
import Langlands.Representation.RealReductive.RhoCoverCharacterDescent
import Langlands.Representation.RealReductive.RhoCoverWeylTranslate
import Mathlib.GroupTheory.Coset.Basic

/-! # Weyl averaging on the ρ-cover of a Cartan subgroup -/

noncomputable section

set_option autoImplicit false

namespace Langlands.RealReductive.RealReductiveGroup

open Classical

universe u v

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
  [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {R : RealReductiveGroup 𝔸 G} {𝔥 : LieSubalgebra ℝ R.lieAlgebra}
  {P : Finset (𝔥 →ₗ[ℝ] ℂ)} (hR : R.IsConnectedRealPoints)
  (hh : R.IsThetaStableCartan 𝔥) (hP : R.IsCartanPositiveSystem 𝔥 P)

local notation "N" => Subgroup.normalizer (R.cartanSubgroup 𝔥 : Set R.zeroGroup)
local notation "W" => R.cartanWeylGroup 𝔥
local notation "hI" => (connectedRealPointsInnerType 𝔸 G R hR)

private theorem normalizerTransport_of_mem_cartanSubgroup (n : N)
    (hn : (n : R.zeroGroup) ∈ R.cartanSubgroup 𝔥) (α : 𝔥 →ₗ[ℝ] ℂ) :
    R.normalizerTransport hI hh n α = α := by
  ext Y
  simp only [normalizerTransport, cartanRootTransport_apply]
  congr 1
  apply Subtype.ext
  rw [coe_cartanAdjointInv]
  exact R.mem_cartanSubgroup.1 ((R.cartanSubgroup 𝔥).inv_mem hn) Y Y.2

private theorem rhoCoverWeylHom_of_mem_cartanSubgroup (n : N)
    (hn : (n : R.zeroGroup) ∈ R.cartanSubgroup 𝔥) (x : R.rhoCover 𝔥 P) :
    rhoCoverWeylHom hI hh hP n x = x := by
  have himage : P.image (R.normalizerTransport hI hh n) = P := by
    rw [show R.normalizerTransport hI hh n = id from
      funext (normalizerTransport_of_mem_cartanSubgroup hR hh n hn), Finset.image_id]
  apply rhoCover_ext
  · simp only [coe_rhoCoverWeylHom, weylConjHom_apply, coe_cartanConj]
    have he := R.commute_of_mem_cartanSubgroup hR hh.1
      ((R.cartanSubgroup 𝔥).inv_mem hn) (x : R.cartanSubgroup 𝔥 × ℂˣ).1.2
    rw [he.eq, mul_assoc, inv_mul_cancel, mul_one]
  · simp [coe_rhoCoverWeylHom, weylConjHom_apply, himage, rhoShiftCharacter_apply]

private theorem rhoCoverWeylHom_eq_of_class_eq {n m : N} (h : (n : W) = (m : W)) :
    rhoCoverWeylHom hI hh hP n = rhoCoverWeylHom hI hh hP m := by
  have hmem : n⁻¹ * m ∈ (R.cartanSubgroup 𝔥).subgroupOf N := QuotientGroup.eq.1 h
  change ((n⁻¹ * m : N) : R.zeroGroup) ∈ R.cartanSubgroup 𝔥 at hmem
  refine MonoidHom.ext ?_
  intro x
  calc
    rhoCoverWeylHom hI hh hP n x =
        rhoCoverWeylHom hI hh hP (n⁻¹ * m) (rhoCoverWeylHom hI hh hP n x) :=
      (rhoCoverWeylHom_of_mem_cartanSubgroup hR hh hP _ hmem _).symm
    _ = rhoCoverWeylHom hI hh hP (n * (n⁻¹ * m)) x :=
      (rhoCoverWeylHom_mul hI hh hP n (n⁻¹ * m) x).symm
    _ = rhoCoverWeylHom hI hh hP m x :=
      congrArg (fun k : N => rhoCoverWeylHom hI hh hP k x) (mul_inv_cancel_left n m)

private theorem imaginarySignature_eq_of_class_eq {n m : N} (h : (n : W) = (m : W)) :
    R.imaginarySignature 𝔥 P (P.image (R.normalizerTransport hI hh n)) =
      R.imaginarySignature 𝔥 P (P.image (R.normalizerTransport hI hh m)) := by
  have hmem : n⁻¹ * m ∈ (R.cartanSubgroup 𝔥).subgroupOf N := QuotientGroup.eq.1 h
  have he : R.normalizerTransport hI hh (n⁻¹ * m) = id :=
    funext (normalizerTransport_of_mem_cartanSubgroup hR hh _ hmem)
  conv_rhs => rw [show m = n * (n⁻¹ * m) by group]
  rw [image_normalizerTransport_mul, he, Finset.image_id]

/-- The Weyl class acts on the ρ-cover by the endomorphism of any normalizer representative.
The maps compose in reverse order, since their first coordinate uses inverse conjugation. -/
def rhoCoverWeylMap (w : W) : R.rhoCover 𝔥 P →* R.rhoCover 𝔥 P :=
  rhoCoverWeylHom hI hh hP (Quotient.out w)

@[simp] theorem rhoCoverWeylMap_mk (n : N) :
    rhoCoverWeylMap hR hh hP (n : W) = rhoCoverWeylHom hI hh hP n :=
  rhoCoverWeylHom_eq_of_class_eq hR hh hP (QuotientGroup.out_eq' (n : W))

theorem rhoCoverWeylMap_mul (w v : W) (x : R.rhoCover 𝔥 P) :
    rhoCoverWeylMap hR hh hP (w * v) x =
      rhoCoverWeylMap hR hh hP v (rhoCoverWeylMap hR hh hP w x) := by
  obtain ⟨n, rfl⟩ := QuotientGroup.mk_surjective w
  obtain ⟨m, rfl⟩ := QuotientGroup.mk_surjective v
  rw [← QuotientGroup.mk_mul, rhoCoverWeylMap_mk, rhoCoverWeylHom_mul,
    rhoCoverWeylMap_mk, rhoCoverWeylMap_mk]

/-- The imaginary signature on Weyl classes for the chosen positive system. -/
def cartanWeylSignature (w : W) : ℂ :=
  R.imaginarySignature 𝔥 P (P.image (R.normalizerTransport hI hh (Quotient.out w)))

@[simp] theorem cartanWeylSignature_mk (n : N) :
    cartanWeylSignature hR hh (P := P) (n : W) =
      R.imaginarySignature 𝔥 P (P.image (R.normalizerTransport hI hh n)) :=
  imaginarySignature_eq_of_class_eq hR hh (QuotientGroup.out_eq' (n : W))

include hP in
theorem cartanWeylSignature_mul (w v : W) :
    cartanWeylSignature hR hh (P := P) (w * v) =
      cartanWeylSignature hR hh (P := P) w * cartanWeylSignature hR hh (P := P) v := by
  obtain ⟨n, rfl⟩ := QuotientGroup.mk_surjective w
  obtain ⟨m, rfl⟩ := QuotientGroup.mk_surjective v
  rw [← QuotientGroup.mk_mul, cartanWeylSignature_mk, imaginarySignature_image_mul hI hh hP,
    cartanWeylSignature_mk, cartanWeylSignature_mk]

private theorem cartanWeylSignature_mul_self (w : W) :
    cartanWeylSignature hR hh (P := P) w * cartanWeylSignature hR hh (P := P) w = 1 := by
  unfold cartanWeylSignature imaginarySignature
  rw [← mul_pow]
  simp

/-- A Weyl map sends a regular lift to a regular lift. -/
theorem rhoCoverWeylMap_mem_regular (w : W) {x : R.rhoCover 𝔥 P}
    (hx : x ∈ R.rhoCoverRegularSet 𝔥 P) :
    rhoCoverWeylMap hR hh hP w x ∈ R.rhoCoverRegularSet 𝔥 P := by
  let n : N := Quotient.out w
  let b := (x : R.cartanSubgroup 𝔥 × ℂˣ).1
  intro α hα
  change ((R.cartanRootCharacter 𝔥 α
    (rhoCoverWeylHom hI hh hP n x : R.cartanSubgroup 𝔥 × ℂˣ).1 : ℂˣ) : ℂ) ≠ 1
  rw [coe_rhoCoverWeylHom, weylConjHom_apply,
    ← cartanRootCharacter_normalizerTransport hI hh n]
  let β := R.normalizerTransport hI hh n α
  change ((R.cartanRootCharacter 𝔥 β b : ℂˣ) : ℂ) ≠ 1
  have hP' := isCartanPositiveSystem_image_normalizerTransport hI hh hP n
  have hβ : R.IsCartanRoot 𝔥 β := hP'.isCartanRoot (Finset.mem_image_of_mem _ hα)
  rcases (hP.1 β).mp hβ with h | h
  · exact hx β h
  · have hneg := cartanRootCharacter_neg (daggerLie_mem_of_isThetaStableCartan hh) β b
    have hne := hx (-β) h
    change ((R.cartanRootCharacter 𝔥 (-β) b : ℂˣ) : ℂ) ≠ 1 at hne
    rw [hneg, Units.val_inv_eq_inv_val] at hne
    intro hb
    exact hne (by simp [hb])

include hP in
private theorem neg_image_sdiff_positives {P' : Finset (𝔥 →ₗ[ℝ] ℂ)}
    (hP' : R.IsCartanPositiveSystem 𝔥 P') : (P' \ P).image (fun α => -α) = P \ P' := by
  ext α
  simp only [Finset.mem_image, Finset.mem_sdiff]
  constructor
  · rintro ⟨β, ⟨hβ, hβn⟩, rfl⟩
    exact ⟨(hP.neg_mem_iff (hP'.isCartanRoot hβ)).2 hβn, hP'.2.1 β hβ⟩
  · rintro ⟨hα, hαn⟩
    exact ⟨-α, ⟨(hP'.neg_mem_iff (hP.isCartanRoot hα)).2 hαn, hP.2.1 α hα⟩,
      neg_neg α⟩

include hh hP in
private theorem prod_sdiff_mul_weylFactors {P' : Finset (𝔥 →ₗ[ℝ] ℂ)}
    (hP' : R.IsCartanPositiveSystem 𝔥 P') (b : R.cartanSubgroup 𝔥) :
    (∏ α ∈ P' \ P, (R.cartanRootCharacter 𝔥 α b : ℂ)) *
        (∏ α ∈ P', (1 - ((R.cartanRootCharacter 𝔥 α b)⁻¹ : ℂˣ) : ℂ)) =
      (-1 : ℂ) ^ (P' \ P).card * ∏ α ∈ P, (1 - ((R.cartanRootCharacter 𝔥 α b)⁻¹ : ℂˣ) : ℂ) := by
  let f : (𝔥 →ₗ[ℝ] ℂ) → ℂ := fun α => 1 - ((R.cartanRootCharacter 𝔥 α b)⁻¹ : ℂˣ)
  let a : (𝔥 →ₗ[ℝ] ℂ) → ℂ := fun α => R.cartanRootCharacter 𝔥 α b
  change (∏ α ∈ P' \ P, a α) * (∏ α ∈ P', f α) = (-1 : ℂ) ^ (P' \ P).card * ∏ α ∈ P, f α
  have hfactor (α : 𝔥 →ₗ[ℝ] ℂ) : a α * f α = -f (-α) := by
    dsimp [a, f]
    rw [cartanRootCharacter_neg (daggerLie_mem_of_isThetaStableCartan hh), inv_inv, mul_sub,
      mul_one, ← Units.val_mul, mul_inv_cancel, Units.val_one]
    ring
  have hsub₁ : P ∩ P' ⊆ P := Finset.inter_subset_left
  have hsub₂ : P ∩ P' ⊆ P' := Finset.inter_subset_right
  have hd₁ : P \ (P ∩ P') = P \ P' := by ext α; simp
  have hd₂ : P' \ (P ∩ P') = P' \ P := by ext α; simp
  rw [← Finset.prod_sdiff hsub₂, hd₂, ← mul_assoc, ← Finset.prod_mul_distrib]
  simp_rw [hfactor]
  rw [Finset.prod_neg, ← Finset.prod_image (f := f) (fun _ _ _ _ h => neg_injective h),
    neg_image_sdiff_positives hP hP', ← hd₁, mul_assoc, Finset.prod_sdiff hsub₁]

/-- For imaginary roots the Weyl denominator transforms by the imaginary signature. -/
theorem weylDenominator_rhoCoverWeylMap
    (hImag : ∀ α, R.IsCartanRoot 𝔥 α → R.IsImaginaryCartanRoot 𝔥 α)
    (w : W) (x : R.rhoCover 𝔥 P) :
    R.weylDenominator 𝔥 P (rhoCoverWeylMap hR hh hP w x) =
      cartanWeylSignature hR hh (P := P) w * R.weylDenominator 𝔥 P x := by
  let n : N := Quotient.out w
  let P' := P.image (R.normalizerTransport hI hh n)
  let b := (x : R.cartanSubgroup 𝔥 × ℂˣ).1
  let z := (x : R.cartanSubgroup 𝔥 × ℂˣ).2
  have hP' := isCartanPositiveSystem_image_normalizerTransport hI hh hP n
  have hfilter : (P' \ P).filter (R.IsImaginaryCartanRoot 𝔥) = P' \ P :=
    Finset.filter_true_of_mem fun α hα => hImag α (hP'.isCartanRoot (Finset.mem_sdiff.1 hα).1)
  have he : cartanWeylSignature hR hh (P := P) w = (-1 : ℂ) ^ (P' \ P).card := by
    unfold cartanWeylSignature imaginarySignature
    exact congrArg (fun s : Finset (𝔥 →ₗ[ℝ] ℂ) => (-1 : ℂ) ^ s.card) hfilter
  have hprod :
      (∏ α ∈ P', (1 - ((R.cartanRootCharacter 𝔥 α b)⁻¹ : ℂˣ) : ℂ)) =
      ∏ α ∈ P, (1 - ((R.cartanRootCharacter 𝔥 α (R.cartanConj 𝔥 n b))⁻¹ : ℂˣ) : ℂ) := by
    dsimp only [P']
    rw [Finset.prod_image fun _ _ _ _ h => normalizerTransport_injective hI hh n h]
    exact Finset.prod_congr rfl fun α _ => by rw [cartanRootCharacter_normalizerTransport hI hh n]
  unfold weylDenominator rhoCoverWeylMap
  rw [coe_rhoCoverWeylHom, weylConjHom_apply, he]
  change ((z * R.rhoShiftCharacter 𝔥 P P' b : ℂˣ) : ℂ) *
      (∏ α ∈ P, (1 - ((R.cartanRootCharacter 𝔥 α (R.cartanConj 𝔥 n b))⁻¹ : ℂˣ) : ℂ)) =
    (-1 : ℂ) ^ (P' \ P).card * ((z : ℂ) * ∏ α ∈ P, (1 - ((R.cartanRootCharacter 𝔥 α b)⁻¹ : ℂˣ) : ℂ))
  rw [← hprod, rhoShiftCharacter_apply, Units.val_mul, Units.coe_prod,
    mul_assoc, prod_sdiff_mul_weylFactors hh hP hP']
  ring

local notation "weylMap" => rhoCoverWeylMap hR hh hP
local notation "ε" => cartanWeylSignature hR hh (P := P)
local notation "Δ" => R.weylDenominator 𝔥 P
local notation "base" => R.rhoCoverProjection 𝔥 P

/-- Averaging a function with a subgroup alternant over the left Weyl cosets
gives a full Weyl alternant. -/
theorem isWeylAlternatingExpansion_of_coset_sum
    (hImag : ∀ α, R.IsCartanRoot 𝔥 α → R.IsImaginaryCartanRoot 𝔥 α)
    (J : Subgroup W) {Φ Θ : R.zeroGroup → ℂ} {η : R.rhoCover 𝔥 P →* ℂˣ} {c d : ℂ}
    (hΦ : ∀ x ∈ R.rhoCoverRegularSet 𝔥 P,
      Δ x * Φ (base x) = d * ∑ᶠ j : J, ε j * (η (weylMap j x) : ℂ))
    (hΘ : ∀ x ∈ R.rhoCoverRegularSet 𝔥 P,
      Θ (base x) = c * ∑ᶠ q : W ⧸ J, Φ (base (weylMap (Quotient.out q) x))) :
    R.IsWeylAlternatingExpansion 𝔥 P Θ η (c * d) := by
  refine ⟨fun w x => (η (weylMap w x) : ℂ), ε, ?_, ?_⟩
  · intro n P' hP'
    have he := (isConjugatePositiveSystem_iff_eq_image_normalizerTransport hI hh n P P').1 hP'
    refine ⟨(cartanWeylSignature_mk hR hh n).trans (congrArg (R.imaginarySignature 𝔥 P) he.symm),
      funext fun x => ?_⟩
    change (η (weylMap (n : W) x) : ℂ) = _
    rw [rhoCoverWeylMap_mk, rhoCoverWeylTranslate_eq hI hh hP n hP']
  · intro x hx
    let : Finite W := R.finite_cartanWeylGroup_of_thetaStable hI hh
    let : Fintype W := Fintype.ofFinite W
    let : Fintype J := Fintype.ofFinite J
    let : Fintype (W ⧸ J) := Fintype.ofFinite (W ⧸ J)
    let f : W → ℂ := fun w => ε w * (η (weylMap w x) : ℂ)
    have hrow (w : W) :
        Δ x * Φ (base (weylMap w x)) = d * ∑ j : J, f (w * (j : W)) := by
      calc
        Δ x * Φ (base (weylMap w x)) =
            ε w * (Δ (weylMap w x) * Φ (base (weylMap w x))) := by
          simp only [weylDenominator_rhoCoverWeylMap hR hh hP hImag, ← mul_assoc,
            cartanWeylSignature_mul_self, one_mul]
        _ = d * ∑ j : J, f (w * (j : W)) := by
          rw [hΦ _ (rhoCoverWeylMap_mem_regular hR hh hP w hx),
            finsum_eq_sum_of_fintype, ← mul_assoc, mul_comm (ε w) d, mul_assoc, Finset.mul_sum]
          congr 1
          apply Finset.sum_congr rfl
          intro j _
          dsimp only [f]
          rw [cartanWeylSignature_mul hR hh hP, rhoCoverWeylMap_mul hR hh hP, mul_assoc]
    have hsum : (∑ q : W ⧸ J, ∑ j : J, f (Quotient.out q * (j : W))) = ∑ w : W, f w := by
      let g : (W ⧸ J) × J → W := fun p => Quotient.out p.1 * (p.2 : W)
      have hclass (q : W ⧸ J) (j : J) : (g (q, j) : W ⧸ J) = q := by
        have h : ((Quotient.out q : W) : W ⧸ J) = (g (q, j) : W ⧸ J) := by
          apply QuotientGroup.eq.2
          change (Quotient.out q)⁻¹ * (Quotient.out q * (j : W)) ∈ J
          simpa only [inv_mul_cancel_left] using j.2
        exact h.symm.trans (QuotientGroup.out_eq' q)
      have hg : Function.Bijective g := by
        constructor
        · rintro ⟨q, j⟩ ⟨p, k⟩ h
          have hqp : q = p := (hclass q j).symm.trans
            ((congrArg (fun w : W => (w : W ⧸ J)) h).trans (hclass p k))
          subst p
          exact congrArg (Prod.mk q) (Subtype.ext (mul_left_cancel h))
        · intro w
          let q : W ⧸ J := w
          have hm : (Quotient.out q)⁻¹ * w ∈ J := QuotientGroup.eq.1 (QuotientGroup.out_eq' q)
          exact ⟨(q, ⟨_, hm⟩), mul_inv_cancel_left _ _⟩
      rw [← hg.sum_comp f, Fintype.sum_prod_type]
    change Δ x * Θ (base x) = (c * d) * ∑ᶠ w : W, f w
    simp only [hΘ x hx, finsum_eq_sum_of_fintype]
    rw [← mul_assoc, mul_comm (Δ x) c, mul_assoc, Finset.mul_sum]
    simp_rw [hrow, ← Finset.mul_sum, hsum, ← mul_assoc]

end Langlands.RealReductive.RealReductiveGroup
