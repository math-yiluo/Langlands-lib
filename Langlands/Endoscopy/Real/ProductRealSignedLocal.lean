import Langlands.Representation.RealReductive.CartanIdentityComponentFormulaParameter

/-! # Retaining the exact sign of the identity-component character formula

This refines the calculation in `EllipticCartanPrescribedNumerator` by specifying
its scalar, and uses the restriction comparison in `CartanIdentityComponentFormulaParameter`.
-/

noncomputable section
set_option autoImplicit false

namespace Langlands.Endoscopy.Real.ProductGlobalization.Cartan

open RealReductive RealReductive.RealReductiveGroup
open scoped BigOperators Classical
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
local notation "wm" => rhoCoverWeylMap hc (And.left hell) hP
local notation "κ" => liftIdentityComponentCartanCharacter (P := P) hI hell Q

/-- An identity-component expansion on the ambient cover with a specified scalar. -/
def ComponentNumerator (Φ : (S).zeroGroup → ℂ) (η : B̃ →* ℂˣ) (d : ℂ) : Prop :=
  ∀ x : B̃₀, x.val ∈ reg → den x.val * Φ (point (p x)) =
    d * ∑ᶠ j : J, ε j * (η (wm j x.val) : ℂ)

theorem ComponentNumerator.prescribed {Φ : (S).zeroGroup → ℂ} {η : B̃ →* ℂˣ} {d : ℂ}
    (hn : ComponentNumerator hc hell hP Φ η d) (hd : d ≠ 0) :
    HasPrescribedIdentityComponentCartanNumerator hc hell hP Φ η :=
  ⟨d,hd,fun y hy => hn ⟨y,hy⟩⟩

include hQ in
set_option maxHeartbeats 850000 in
private theorem signed_of_compactFormula
    {η : B̃ →* ℂˣ} (hη : R.IsGenuineRhoCoverCharacter h P η)
    {lam : h →ₗ[ℝ] ℂ} (hLam : R.IsRhoCoverDifferential h P η lam)
    {Θ : (S).zeroGroup → ℂ}
    (hformula : (S).IsCompactCartanCharacterFormula t (res lam) (res '' (Q : Set (h →ₗ[ℝ] ℂ))) Θ) :
    ComponentNumerator hc hell hP Θ η (identityComponentCartanNumeratorSign P Q hc) := by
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
  intro x hreg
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

local notation "t₀" => R.zeroCartanSubalgebra hI h
local notation "t₁" => identityComponentCartanSubalgebra R₀ t₀
local notation "t₂" => identityComponentCartan R₀ t₀
local notation "restr" => R.zeroCartanIdentityComponentRestriction hI h

private theorem transport_compactCartanFormula
    {tAux tAux' : LieSubalgebra ℝ (S).lieAlgebra} (ht : tAux = tAux')
    (r : (h →ₗ[ℝ] ℂ) → (tAux →ₗ[ℝ] ℂ)) (r' : (h →ₗ[ℝ] ℂ) → (tAux' →ₗ[ℝ] ℂ))
    (hr : ∀ α (x : tAux) (y : tAux'), (x : (S).lieAlgebra) = y → r α x = r' α y)
    {lam : h →ₗ[ℝ] ℂ} {Q : Set (h →ₗ[ℝ] ℂ)} {Θ : (S).zeroGroup → ℂ}
    (hf : (S).IsCompactCartanCharacterFormula tAux (r lam) (r '' Q) Θ) :
    (S).IsCompactCartanCharacterFormula tAux' (r' lam) (r' '' Q) Θ := by
  subst tAux'
  have hr' : r = r' := funext fun α => LinearMap.ext fun X => hr α X X rfl
  exact hr' ▸ hf

include hQ in
/-- The signed alternant with the original genuine character as its seed. -/
theorem signed_of_restrictedFormula
    {η : B̃ →* ℂˣ} (hη : R.IsGenuineRhoCoverCharacter h P η)
    {lam : h →ₗ[ℝ] ℂ} (hLam : R.IsRhoCoverDifferential h P η lam)
    {Θ : (S).zeroGroup → ℂ} (hf : R.HasRestrictedCompactCartanCharacterFormula hI h lam Q Θ) :
    ComponentNumerator hc hell hP Θ η (identityComponentCartanNumeratorSign P Q hc) := by
  have ht := (R₀).identityComponentCartan_eq_identityComponentCartanSubalgebra t₀
  have hr (α : h →ₗ[ℝ] ℂ) (X : t₁) (Y : t₂) (hXY : (X : (S).lieAlgebra) = Y) :
      restr α X = res α Y := by
    rw [cartanIdentityComponentRootRestriction_apply]
    apply R.zeroCartanIdentityComponentRestriction_apply_of_eq
    change ((X : (S).lieAlgebra) : A) =
      ((R.zeroLieInclusion hI ((R₀).cartanEquivFromIdentityComponent t₀ Y : (R₀).lieAlgebra)) :
        A)
    rw [R.coe_zeroLieInclusion]
    exact congrArg (fun Z : (S).lieAlgebra => (Z : A)) hXY
  exact signed_of_compactFormula hc hell hP hQ hη hLam
    (transport_compactCartanFormula hc ht.symm restr res hr hf)

end Langlands.Endoscopy.Real.ProductGlobalization.Cartan
