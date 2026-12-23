import Langlands.Endoscopy.Real.ProductRealEllipticCharacter
import Langlands.Representation.RealReductive.InvariantIntegralPositiveSystemTransfer

/-! # Changing the positive system in a cover coefficient -/

noncomputable section
set_option autoImplicit false
open scoped Classical

namespace Langlands.Endoscopy.Real.ProductGlobalization.Cartan

open RealReductive RealReductive.RealReductiveGroup CM Parameter Weil.Archimedean TorusCocycle
open scoped RealReductive

universe u v r
variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A] {G : Type v} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] {R : RealReductiveGroup A G} {𝔥 : LieSubalgebra ℝ R.lieAlgebra}
  {P Q : Finset (𝔥 →ₗ[ℝ] ℂ)} (hc : R.IsConnectedRealPoints) (ht : R.IsCompactCartan 𝔥)
  (hP : R.IsCartanPositiveSystem 𝔥 P) (hQ : R.IsCartanPositiveSystem 𝔥 Q)

local notation "hh" => IsCompactCartan.isThetaStableCartan R ht
local notation "hd" => daggerLie_mem_of_isThetaStableCartan hh
local notation "sgn" => (-1 : ℂ) ^ Finset.card (Q \ P)

/-- Positive-system transfer as a group homomorphism of the two covers. -/
def switchCover : R.rhoCover 𝔥 P →* R.rhoCover 𝔥 Q where
  toFun := rhoCoverTransferMap hd hP hQ
  map_one' := by
    refine Subtype.ext (Prod.ext rfl ?_)
    change (1 : ℂˣ) * ∏ α ∈ Q \ P, R.cartanRootCharacter 𝔥 α 1 = 1
    simp
  map_mul' x y := by
    refine Subtype.ext (Prod.ext rfl ?_)
    change x.val.2 * y.val.2 * (∏ α ∈ Q \ P, R.cartanRootCharacter 𝔥 α (x.val.1 * y.val.1)) =
      (x.val.2 * ∏ α ∈ Q \ P, R.cartanRootCharacter 𝔥 α x.val.1) *
        (y.val.2 * ∏ α ∈ Q \ P, R.cartanRootCharacter 𝔥 α y.val.1)
    simp only [map_mul, Finset.prod_mul_distrib]
    ac_rfl

theorem continuous_switchCover : Continuous (switchCover ht hP hQ) := by
  have h₁ : Continuous (fun y : R.rhoCover 𝔥 P => y.val.1) := continuous_subtype_val.fst
  have h₂ : Continuous (fun y : R.rhoCover 𝔥 P => y.val.2) := continuous_subtype_val.snd
  change Continuous (fun y : R.rhoCover 𝔥 P => rhoCoverTransferMap hd hP hQ y)
  apply Continuous.subtype_mk
  change Continuous (fun y : R.rhoCover 𝔥 P =>
    (y.val.1, y.val.2 * ∏ α ∈ Q \ P, R.cartanRootCharacter 𝔥 α y.val.1))
  simp_rw [← rhoShiftCharacter_apply]
  exact h₁.prodMk (h₂.mul ((continuous_rhoShiftCharacter P Q).comp h₁))

theorem switchCover_twice (x : R.rhoCover 𝔥 P) :
    switchCover ht hQ hP (switchCover ht hP hQ x) = x :=
  rhoCoverTransferMap_rhoCoverTransferMap hh hQ hP x

theorem switchCover_cancel (η : R.rhoCover 𝔥 P →* ℂˣ) :
    (η.comp (switchCover ht hQ hP)).comp (switchCover ht hP hQ) = η := by
  refine MonoidHom.ext fun x => ?_
  rw [MonoidHom.comp_apply, MonoidHom.comp_apply, switchCover_twice ht hP hQ]

variable {η : R.rhoCover 𝔥 P →* ℂˣ} {Θ : R.zeroGroup → ℂ} {a : ℂ}

/-- Transport every term and absorb the change in the denominator into the coefficients. -/
theorem coefficient_switch (h : R.IsRhoCoverCoefficient 𝔥 P Θ η a) :
    R.IsRhoCoverCoefficient 𝔥 Q Θ (η.comp (switchCover ht hQ hP)) (sgn * a) := by
  obtain ⟨s,b,he,hc,hb⟩ := h
  let F (χ : R.rhoCover 𝔥 P →* ℂˣ) := χ.comp (switchCover ht hQ hP)
  let D (χ : R.rhoCover 𝔥 Q →* ℂˣ) := χ.comp (switchCover ht hP hQ)
  have hi : Function.LeftInverse D F := fun χ => switchCover_cancel ht hP hQ χ
  refine ⟨s.image F,fun χ => sgn * b (D χ),?_,?_,?_⟩
  · intro hm
    obtain ⟨ψ,hψ,heq⟩ := Finset.mem_image.mp hm
    exact he (hi.injective (show F ψ = F η from heq) ▸ hψ)
  · intro χ hχ
    obtain ⟨ψ,hψ,rfl⟩ := Finset.mem_image.mp hχ
    exact (hc ψ hψ).comp (continuous_switchCover ht hQ hP)
  · intro y hy
    let x := switchCover ht hQ hP y
    have hx : x ∈ R.rhoCoverRegularSet 𝔥 P := rhoCoverTransferMap_mem_rhoCoverRegularSet hh hP hQ hy
    have hw : R.weylDenominator 𝔥 Q y = sgn * R.weylDenominator 𝔥 P x := by
      have hw' : R.weylDenominator 𝔥 Q (switchCover ht hP hQ x) = sgn * R.weylDenominator 𝔥 P x :=
        weylDenominator_rhoCoverTransferMap hd hP hQ x
      rwa [show switchCover ht hP hQ x = y from switchCover_twice ht hQ hP y] at hw'
    rw [hw, mul_assoc]
    change sgn * (R.weylDenominator 𝔥 P x * Θ x.val.1.val) = _
    rw [hb x hx, mul_add, Finset.mul_sum, Finset.sum_image hi.injective.injOn]
    simp only [hi _, mul_assoc]
    rfl

namespace Frame

variable {s : Shape} (F : Frame R 𝔥 P s)

theorem ellipticCharacter_switch (e : Index s → ℤ) :
    (F.ellipticCharacter hc ht Q e).comp (switchCover ht hP hQ) = F.weightLift e := by
  rw [← F.ellipticCharacter_self hc ht e]
  refine MonoidHom.ext fun x => ?_
  let ψ := (torusBase e).comp (F.toTorus hc ht)
  change (x.val.2 * ∏ α ∈ Q \ P, R.cartanRootCharacter 𝔥 α x.val.1) *
    (ψ x.val.1 / R.rhoShiftCharacter 𝔥 P Q x.val.1) =
      x.val.2 * (ψ x.val.1 / R.rhoShiftCharacter 𝔥 P P x.val.1)
  rw [rhoShiftCharacter_apply, mul_assoc, mul_div_cancel, rhoShiftCharacter_apply,
    Finset.sdiff_self, Finset.prod_empty, div_one]

theorem weightLift_switch (e : Index s → ℤ) :
    (F.weightLift e).comp (switchCover ht hQ hP) = F.ellipticCharacter hc ht Q e := by
  rw [← F.ellipticCharacter_switch hc ht hP hQ, switchCover_cancel ht hQ hP]

end Frame
end Langlands.Endoscopy.Real.ProductGlobalization.Cartan
