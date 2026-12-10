import Langlands.Representation.RealReductive.EllipticCartanExpansionExtension
import Langlands.Representation.RealReductive.EllipticCartanNormalizerComponents

/-! # Averaging an elliptic Cartan numerator over the component group -/

noncomputable section

set_option autoImplicit false

namespace Langlands.RealReductive.RealReductiveGroup

open Function

universe u v

variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A] [TopologicalSpace A]
  [IsModuleTopology ℝ A] {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {R : RealReductiveGroup A G} {𝔥 : LieSubalgebra ℝ R.lieAlgebra}
  {P : Finset (𝔥 →ₗ[ℝ] ℂ)}

local notation "B" => R.cartanSubgroup 𝔥
local notation "N" => Subgroup.normalizer (B : Set R.zeroGroup)
local notation "H" => Subgroup.connectedComponentOfOne R.zeroGroup
local notation "W" => R.cartanWeylGroup 𝔥
local notation "Q" => R.zeroGroup ⧸ H
local notation "πW" => QuotientGroup.mk' (Subgroup.subgroupOf B N)
local notation "πQ" => R.cartanNormalizerComponentMap 𝔥

attribute [local instance] connectedComponentNormal

variable (R 𝔥) in
/-- The Weyl subgroup represented by normalizer elements in the identity component. -/
def cartanIdentityComponentWeylSubgroup : Subgroup W :=
  Subgroup.map πW (MonoidHom.ker πQ)

local notation "J" => cartanIdentityComponentWeylSubgroup R 𝔥

instance : Subgroup.Normal J :=
  Subgroup.Normal.map (inferInstance : (MonoidHom.ker πQ).Normal) πW
    (QuotientGroup.mk'_surjective _)

variable (hell : R.IsEllipticCartan 𝔥) (hI : R.IsInnerType)

variable (R 𝔥) in
private theorem ker_normalizerComponent_le :
    MonoidHom.ker πQ ≤ ((QuotientGroup.mk' J).comp πW).ker := by
  intro n hn
  change ((πW n : W) : W ⧸ J) = 1
  exact (QuotientGroup.eq_one_iff (πW n)).mpr (Subgroup.mem_map_of_mem πW hn)

/-- Every component gives a Weyl coset modulo the normalizer in the identity component. -/
def cartanComponentToWeylQuotient : Q →* W ⧸ J :=
  (QuotientGroup.lift (MonoidHom.ker πQ) ((QuotientGroup.mk' J).comp πW)
    (ker_normalizerComponent_le R 𝔥)).comp
    (QuotientGroup.quotientKerEquivOfSurjective πQ
      (R.surjective_cartanNormalizerComponentMap hI hell)).symm.toMonoidHom

@[simp] theorem cartanComponentToWeylQuotient_apply (n : N) :
    cartanComponentToWeylQuotient hell hI (πQ n) = ((n : W) : W ⧸ J) := by
  let e := QuotientGroup.quotientKerEquivOfSurjective πQ
    (R.surjective_cartanNormalizerComponentMap hI hell)
  have he : e (n : N ⧸ MonoidHom.ker πQ) = πQ n := rfl
  change QuotientGroup.lift (MonoidHom.ker πQ) ((QuotientGroup.mk' J).comp πW)
    (ker_normalizerComponent_le R 𝔥) (e.symm (πQ n)) = _
  rw [← he, e.symm_apply_apply]
  rfl

theorem surjective_cartanComponentToWeylQuotient :
    Surjective (cartanComponentToWeylQuotient hell hI) := by
  intro q
  obtain ⟨w, rfl⟩ := QuotientGroup.mk_surjective q
  obtain ⟨n, rfl⟩ := QuotientGroup.mk_surjective w
  exact ⟨πQ n, cartanComponentToWeylQuotient_apply hell hI n⟩

private theorem sum_comp_surjective {D E : Type*} [Group D] [Group E]
    [Fintype D] [Fintype E] (f : D →* E) (hf : Surjective f) (g : E → ℂ) :
    (∑ x : D, g (f x)) = (Nat.card f.ker : ℂ) * ∑ y : E, g y := by
  classical
  rw [← Fintype.sum_fiberwise (fun x => f x) (fun x => g (f x)), Finset.mul_sum]
  refine Finset.sum_congr rfl fun y _ => ?_
  have hcard : Fintype.card (f ⁻¹' ({y} : Set E)) = Nat.card f.ker :=
    (Nat.card_eq_fintype_card).symm.trans (Nat.card_congr (f.fiberEquivKerOfSurjective hf y))
  calc
    _ = ∑ _ : f ⁻¹' ({y} : Set E), g y :=
      Finset.sum_congr rfl fun x _ => congrArg g x.2
    _ = _ := by rw [Finset.sum_const, Finset.card_univ, hcard, nsmul_eq_mul]

private def leftWeylFiberEquiv (w : W) : J ≃ {v : W // (v : W ⧸ J) = w} where
  toFun j := ⟨w * j, (QuotientGroup.eq.mpr (by simpa only [inv_mul_cancel_left] using j.2)).symm⟩
  invFun v := ⟨w⁻¹ * v, QuotientGroup.eq.mp v.2.symm⟩
  left_inv j := Subtype.ext (inv_mul_cancel_left w j.1)
  right_inv v := Subtype.ext (mul_inv_cancel_left w v.1)

variable (hconn : R.IsConnectedRealPoints) (hP : R.IsCartanPositiveSystem 𝔥 P)

local notation "innerOfConnected" => connectedRealPointsInnerType A G R hconn
local notation "Δ" => R.weylDenominator 𝔥 P
local notation "proj" => R.rhoCoverProjection 𝔥 P
local notation "reg" => R.rhoCoverRegularSet 𝔥 P
local notation "weylMap" => rhoCoverWeylMap hconn (And.left hell) hP
local notation "ε" => cartanWeylSignature hconn (And.left hell) (P := P)

/-- Weyl transport preserves the part of the ρ-cover over the identity component. -/
theorem rhoCoverWeylMap_mem_onIdentityComponent (w : W) {x : R.rhoCover 𝔥 P}
    (hx : x ∈ R.rhoCoverOnIdentityComponent 𝔥 P) :
    weylMap w x ∈ R.rhoCoverOnIdentityComponent 𝔥 P := by
  obtain ⟨n, rfl⟩ := QuotientGroup.mk_surjective w
  rw [rhoCoverWeylMap_mk]
  change ((rhoCoverWeylHom innerOfConnected hell.1 hP n x).1.1 : R.zeroGroup) ∈ H
  rw [coe_rhoCoverWeylHom, weylConjHom_apply, coe_cartanConj]
  have hx' : (x.1.1 : R.zeroGroup) ∈ H := hx
  simpa only [inv_inv] using
    (inferInstance : Subgroup.Normal H).conj_mem _ hx' (n : R.zeroGroup)⁻¹

/-- A character given locally by an alternant for the identity-component Weyl subgroup
gives a full Weyl alternant after summing its normalizer translates over the components. -/
theorem weylAlternant_of_component_sum
    (r : Q → N) (hr : ∀ q, πQ (r q) = q)
    {Φ Θ : R.zeroGroup → ℂ} {η : R.rhoCover 𝔥 P →* ℂˣ} {c d : ℂ}
    (hΦ : ∀ x ∈ R.rhoCoverOnIdentityComponent 𝔥 P, x ∈ reg →
      Δ x * Φ (proj x) = d * ∑ᶠ j : J, ε j * (η (weylMap j x) : ℂ))
    (hΘ : ∀ x ∈ R.rhoCoverOnIdentityComponent 𝔥 P, x ∈ reg →
      Θ (proj x) = c * ∑ᶠ q : Q, Φ (proj (weylMap (r q : W) x))) :
    ∀ x ∈ R.rhoCoverOnIdentityComponent 𝔥 P, x ∈ reg →
      Δ x * Θ (proj x) =
        (c * d * (Nat.card (cartanComponentToWeylQuotient hell innerOfConnected).ker : ℂ)) *
          rhoCoverWeylAlternant hconn hell.1 hP η x := by
  classical
  intro x hx hxreg
  let : Finite Q := (compactCartanIdentityComponent (R.zeroReductive innerOfConnected)).2.2.1
  let : Finite W := R.finite_cartanWeylGroup_of_thetaStable innerOfConnected hell.1
  let : Fintype Q := Fintype.ofFinite Q
  let : Fintype W := Fintype.ofFinite W
  let : Fintype J := Fintype.ofFinite J
  let : Fintype (W ⧸ J) := Fintype.ofFinite (W ⧸ J)
  let φ := cartanComponentToWeylQuotient hell innerOfConnected
  let f (w : W) : ℂ := ε w * (η (weylMap w x) : ℂ)
  let row (p : W ⧸ J) : ℂ := ∑ w : {w : W // (w : W ⧸ J) = p}, f w.1
  have hImag : ∀ α, R.IsCartanRoot 𝔥 α → R.IsImaginaryCartanRoot 𝔥 α :=
    fun _ => isImaginaryCartanRoot_of_isEllipticCartan hell
  have hsquare (w : W) : ε w * ε w = 1 := by
    unfold cartanWeylSignature imaginarySignature
    rw [← mul_pow]
    simp
  have hrow (w : W) : Δ x * Φ (proj (weylMap w x)) = d * row w := by
    calc
      _ = ε w * (Δ (weylMap w x) * Φ (proj (weylMap w x))) := by
        rw [weylDenominator_rhoCoverWeylMap hconn hell.1 hP hImag, ← mul_assoc, ← mul_assoc,
          hsquare, one_mul]
      _ = d * ∑ j : J, f (w * (j : W)) := by
        rw [hΦ _ (rhoCoverWeylMap_mem_onIdentityComponent hell hconn hP w hx)
          (rhoCoverWeylMap_mem_regular hconn hell.1 hP w hxreg), finsum_eq_sum_of_fintype,
          ← mul_assoc, mul_comm (ε w) d, mul_assoc, Finset.mul_sum]
        congr 1
        refine Finset.sum_congr rfl fun j _ => ?_
        dsimp only [f]
        rw [cartanWeylSignature_mul hconn hell.1 hP, rhoCoverWeylMap_mul hconn hell.1 hP, mul_assoc]
      _ = d * row w := by
        congr 1
        exact (leftWeylFiberEquiv w).sum_comp (fun y => f y.1)
  have hrφ (q : Q) : ((r q : W) : W ⧸ J) = φ q := by
    exact (cartanComponentToWeylQuotient_apply hell innerOfConnected (r q)).symm.trans
      (congrArg φ (hr q))
  have hsum : (∑ p : W ⧸ J, row p) = ∑ w : W, f w :=
    Fintype.sum_fiberwise (fun w : W => (w : W ⧸ J)) f
  simp only [hΘ x hx hxreg, rhoCoverWeylAlternant, finsum_eq_sum_of_fintype]
  change Δ x * (c * ∑ q, Φ (proj (weylMap (r q : W) x))) = (c * d * _) * ∑ w, f w
  rw [mul_left_comm, Finset.mul_sum]
  simp_rw [hrow, hrφ, ← Finset.mul_sum]
  rw [sum_comp_surjective φ (surjective_cartanComponentToWeylQuotient hell innerOfConnected),
    hsum, ← mul_assoc, ← mul_assoc]

end Langlands.RealReductive.RealReductiveGroup
