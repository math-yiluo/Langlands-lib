import Langlands.Representation.RealReductive.EllipticCartanIdentityComponentExponential
import Langlands.Representation.RealReductive.EllipticCartanInducedOccurrence
import Langlands.Representation.RealReductive.EllipticCartanWeylSignProof

/-! # The prescribed numerator on an elliptic Cartan -/

noncomputable section

set_option autoImplicit false

namespace Langlands.RealReductive.RealReductiveGroup

open scoped BigOperators

attribute [local instance 100] LieRing.ofAssociativeRing

universe u v

variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A]
  {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {R : RealReductiveGroup A G} {h : LieSubalgebra ℝ R.lieAlgebra}
  {P Q : Finset (h →ₗ[ℝ] ℂ)}
  (hc : R.IsConnectedRealPoints) (hell : R.IsEllipticCartan h)
  (hP : R.IsCartanPositiveSystem h P) (hQ : R.IsCartanPositiveSystem h Q)

local notation "hI" => connectedRealPointsInnerType A G R hc
local notation "D" => R.zeroGroup
local notation "H" => Subgroup.connectedComponentOfOne D
local notation "R₀" => R.zeroReductive hI
local notation "S" => RealReductiveGroup.identityComponent R₀
local notation "t" => identityComponentCartan R₀ (R.zeroCartanSubalgebra hI h)
local notation "T" => compactCartanSubgroup S t
local notation "N₁" => weylNormalizer (Subgroup.connectedComponentOfOne H) T
local notation "W₁" => compactWeylGroup S t
local notation "J" => cartanIdentityComponentWeylSubgroup R h
local notation "iN" => R.cartanIdentityComponentNormalizerInclusion hI hc hell
local notation "φ" => R.cartanIdentityComponentWeylEquiv hI hc hell
local notation "B" => R.cartanSubgroup h
local notation "B̃" => R.rhoCover h P
local notation "B̃₀" => rhoCoverOnIdentityComponent R h P
local notation "proj" => R.rhoCoverProjection h P
local notation "p" => rhoCoverProjectionToIdentityComponent (R := R) (𝔥 := h) (P := P)
local notation "π" => rhoCoverCompactCartanProjection (P := P) hI (And.left (And.left hell))
local notation "point" => zeroGroupIdentityComponentPoint R hI
local notation "den" => R.weylDenominator h P
local notation "reg" => R.rhoCoverRegularSet h P
local notation "res" => R.cartanIdentityComponentRootRestriction hI h
local notation "ε" => cartanWeylSignature hc (And.left hell) (P := P)
local notation "wh" => rhoCoverWeylMapOnIdentityComponent hc hell hP
local notation "κ" => liftIdentityComponentCartanCharacter (P := P) hI hell Q

open Classical in
variable (P Q) in
/-- The sign in the local ρ-cover formula combines the compact Cartan sign of the identity
component with the sign from changing the positive system from `Q` to `P`. -/
def identityComponentCartanNumeratorSign : ℂ :=
  (-1 : ℂ) ^ ((Module.finrank ℝ (S).pSpace -
    Module.finrank ℝ (S).lieSplitComponent) / 2) * (-1 : ℂ) ^ (Q \ P).card

include hQ in
open Classical in
set_option maxHeartbeats 850000 in
/-- The compact Cartan formula with the restricted differential of a genuine character gives
its prescribed identity-component numerator with a nonzero scalar. -/
theorem hasPrescribedIdentityComponentCartanNumerator_of_compactCartanFormula
    {η : B̃ →* ℂˣ} (hη : R.IsGenuineRhoCoverCharacter h P η)
    {lam : h →ₗ[ℝ] ℂ} (hLam : R.IsRhoCoverDifferential h P η lam)
    {Θ : (S).zeroGroup → ℂ}
    (hformula : (S).IsCompactCartanCharacterFormula t (res lam) (res '' (Q : Set (h →ₗ[ℝ] ℂ))) Θ) :
    HasPrescribedIdentityComponentCartanNumerator hc hell hP Θ η := by
  let Δ := res '' (Q : Set (h →ₗ[ℝ] ℂ))
  obtain ⟨ξ, d, ζ, _, hξd, hζ, hf⟩ := hformula
  have hdiff (n : N₁) :=
    (hξd n (fun _ hx => R.adjoint_mem_identityComponentCartan hI hc hell n hx)
      (fun _ hx => R.adjoint_inv_mem_identityComponentCartan hI hc hell n hx)).1
  have hdiff₁ : (S).IsCharacterDifferential t (ξ 1) (res lam - rho Δ) := by
    have he : (S).weylAct t (1 : N₁)
        (fun _ hx => R.adjoint_inv_mem_identityComponentCartan hI hc hell (1 : N₁) hx) (res lam) =
        res lam := by
      ext X
      rw [weylAct_apply]
      congr 1
      apply Subtype.ext
      simp
    simpa only [he, QuotientGroup.mk_one] using hdiff (1 : N₁)
  have hcomp (x : B̃₀) : proj x.1 ∈ connectedComponent (1 : B) :=
    ((R.rhoCoverCartanComponentEquiv hc hI hell P).symm x).2
  have hseed (x : B̃₀) : κ (ξ 1) x = η x.1 := by
    obtain ⟨Y, hY⟩ := R.exists_cartanZeroExp_of_mem_connectedComponent hc hell.1.1 (hcomp x)
    obtain ⟨X, hXY, hX⟩ := exists_identityComponentCartan_exp hI hell.1.1 Y
    have hxexp : (π x : H) = (S).exp (X : (S).lieAlgebra) := by
      apply Subtype.ext
      rw [coe_rhoCoverCompactCartanProjection, hX]
      exact hY.symm
    have heta := rhoCoverCharacterToBase_exp hη hLam Y (proj x.1) hY.symm
    change (rhoCoverCharacterToBase hη x.1.val.1 : ℂ) = _ at heta
    rw [rhoCoverCharacterToBase_apply, Units.val_div_eq_div_val, LinearMap.sub_apply] at heta
    apply Units.ext
    rw [liftIdentityComponentCartanCharacter_of_exp hI hc hell hP hQ (Δ := Δ) rfl hdiff₁ x X hxexp,
      R.cartanIdentityComponentRootRestriction_apply, hXY]
    exact (mul_comm _ _).trans ((div_eq_iff (Units.ne_zero _)).mp heta).symm
  have hsign (n : N₁) : d (QuotientGroup.mk n) = ε (φ (QuotientGroup.mk n)) := by
    have hg := conjSubalgebra_eq_of_mem_normalizer hI hell.1 (iN n).2
    have hn : ∀ X ∈ h.toSubmodule, R.adjoint ((iN n : D) : G) X ∈ h.toSubmodule :=
      fun _ hX => adjoint_mem_of_conjSubalgebra_eq hg hX
    have hP' := (isConjugatePositiveSystem_iff_eq_image_normalizerTransport hI hell.1 (iN n)
      P (P.image (R.normalizerTransport hI hell.1 (iN n)))).mpr rfl
    rw [(hξd n (fun _ hx => R.adjoint_mem_identityComponentCartan hI hc hell n hx)
        (fun _ hx => R.adjoint_inv_mem_identityComponentCartan hI hc hell n hx)).2,
      coe_cartanIdentityComponentWeylEquiv_mk, cartanWeylSignature_mk,
      ← R.det_adjoint_restrict_cartanIdentityComponent hI hc hell n hn]
    exact (R.ellipticCartanWeylSign_of_mem_connectedComponentOfOne hell hP (iN n : D)
      (n : H).2 hn hP').symm
  let a := (-1 : ℂ) ^ ((Module.finrank ℝ (S).pSpace -
    Module.finrank ℝ (S).lieSplitComponent) / 2)
  let b := (-1 : ℂ) ^ (Q \ P).card
  have hb : b * b = 1 := by
    dsimp only [b]
    rw [← mul_pow]
    simp
  let : Finite (R.cartanWeylGroup h) := R.finite_cartanWeylGroup_of_thetaStable hI hell.1
  let : Fintype J := Fintype.ofFinite J
  let : Finite W₁ := Finite.of_injective φ (φ).injective
  let : Fintype W₁ := Fintype.ofFinite W₁
  refine ⟨identityComponentCartanNumeratorSign P Q hc,
    mul_ne_zero (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero))
    (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)), ?_⟩
  intro y hy hreg
  let x : B̃₀ := ⟨y, hy⟩
  change den x.1 * Θ (point (p x)) = a * b * ∑ᶠ j : J, ε j * (η (wh j x).1 : ℂ)
  let z : ℂ := (x.1.1.2 * R.rhoShiftCharacter h P Q (proj x.1) : ℂˣ)
  let F := ∏ᶠ α ∈ Δ, (1 - (ζ α (π x) : ℂ))
  have hreg' : (S).IsRegular (p x) :=
    coe_rhoCoverCompactCartanProjection hI hell.1.1 x ▸
      isRegular_rhoCoverCompactCartanProjection hI hc hell hP x hreg
  have hF : Θ (point (p x)) * F = a * ∑ w : W₁, d w * (ξ w (π x) : ℂ) := by
    have hxT : p x ∈ T := coe_rhoCoverCompactCartanProjection hI hell.1.1 x ▸ (π x).2
    have ht : (⟨p x, hxT⟩ : T) = π x :=
      Subtype.ext (coe_rhoCoverCompactCartanProjection hI hell.1.1 x).symm
    have h := hf (point (p x)) hxT hreg'
    change Θ (point (p x)) * ∏ᶠ α ∈ Δ, (1 - (ζ α ⟨p x, hxT⟩ : ℂ)) =
      a * ∑ᶠ w : W₁, d w * (ξ w ⟨p x, hxT⟩ : ℂ) at h
    simpa only [F, ht, finsum_eq_sum_of_fintype] using h
  have hden : z * F = b * den x.1 := by
    dsimp only [F]
    rw [R.identityComponent_rootCharacter_prod hI h hell.1 hQ (Δ := Δ) rfl ζ hζ,
      cartanIdentityComponentInclusion_rhoCoverCompactCartanProjection]
    have he := weylDenominator_rhoCoverTransferMap
      (daggerLie_mem_of_isThetaStableCartan hell.1) hP hQ x.1
    dsimp only [z]
    rw [rhoShiftCharacter_apply]
    exact he
  calc
    den x.1 * Θ (point (p x)) = b * (b * den x.1) * Θ (point (p x)) := by
      rw [← mul_assoc, hb, one_mul]
    _ = b * (z * (Θ (point (p x)) * F)) := by rw [← hden]; ring
    _ = (a * b) * ∑ w : W₁, d w * (κ (ξ w) x : ℂ) := by
      rw [hF, mul_left_comm z a, Finset.mul_sum, ← mul_assoc, mul_comm b a]
      congr 1
      refine Finset.sum_congr rfl fun w _ => ?_
      rw [liftIdentityComponentCartanCharacter_apply, Units.val_mul]
      exact mul_left_comm _ _ _
    _ = (a * b) * ∑ w : W₁, ε (φ w) * (η (wh (φ w) x).1 : ℂ) := by
      congr 1
      refine Finset.sum_congr rfl fun w _ => ?_
      obtain ⟨n, rfl⟩ := QuotientGroup.mk_surjective w
      rw [hsign n, liftIdentityComponentCartanCharacter_eq_weylMap_of_connectedComponent
        hI hc hell hP hQ (Δ := Δ) rfl n hdiff₁ (hdiff n) x (hcomp x), hseed]
    _ = _ := by
      rw [finsum_eq_sum_of_fintype]
      congr 1
      exact Fintype.sum_equiv (φ).toEquiv _ _ fun _ => rfl

end Langlands.RealReductive.RealReductiveGroup
