import Langlands.Representation.RealReductive.EllipticCartanIdentityComponentLift
import Langlands.Representation.RealReductive.EllipticRhoCover
import Langlands.Representation.RealReductive.LimitOfDiscreteSeriesCartanNumeratorReductionStatement

/-! # The connected Cartan formula on the elliptic ρ-cover -/

noncomputable section

set_option autoImplicit false

namespace Langlands.RealReductive.RealReductiveGroup

open scoped BigOperators

attribute [local instance 100] LieRing.ofAssociativeRing

universe u v

variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A] {G : Type v} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] {R : RealReductiveGroup A G}
  (hI : R.IsInnerType) {𝔥 : LieSubalgebra ℝ R.lieAlgebra} {P : Finset (𝔥 →ₗ[ℝ] ℂ)}
  (hconn : R.IsConnectedRealPoints) (hell : R.IsEllipticCartan 𝔥)
  (hP : R.IsCartanPositiveSystem 𝔥 P)

local notation "D" => R.zeroGroup
local notation "H" => Subgroup.connectedComponentOfOne D
local notation "R₀" => R.zeroReductive hI
local notation "S" => RealReductiveGroup.identityComponent R₀
local notation "𝔱" => identityComponentCartan R₀ (R.zeroCartanSubalgebra hI 𝔥)
local notation "T" => compactCartanSubgroup S 𝔱
local notation "N₁" => weylNormalizer (Subgroup.connectedComponentOfOne H) T
local notation "W₁" => compactWeylGroup S 𝔱
local notation "W" => R.cartanWeylGroup 𝔥
local notation "J" => cartanIdentityComponentWeylSubgroup R 𝔥
local notation "iN" => R.cartanIdentityComponentNormalizerInclusion hI hconn hell
local notation "φ" => R.cartanIdentityComponentWeylEquiv hI hconn hell
local notation "B" => R.cartanSubgroup 𝔥
local notation "Btilde₀" => rhoCoverOnIdentityComponent R 𝔥 P
local notation "proj" => R.rhoCoverProjection 𝔥 P
local notation "p" => rhoCoverProjectionToIdentityComponent (R := R) (𝔥 := 𝔥) (P := P)
local notation "point" => zeroGroupIdentityComponentPoint R hI
local notation "π" => rhoCoverCompactCartanProjection (P := P) hI (And.left (And.left hell))
local notation "den" => R.weylDenominator 𝔥 P
local notation "reg" => R.rhoCoverRegularSet 𝔥 P
local notation "wh" => rhoCoverWeylMapOnIdentityComponent hconn hell hP
local notation "ε" => cartanWeylSignature hconn (And.left hell) (P := P)

private theorem projection_weylMap_of_compactNormalizer (n : N₁) (x : Btilde₀) :
    p (wh (φ (QuotientGroup.mk n)) x) = (n : H)⁻¹ * p x * (n : H) := by
  apply Subtype.ext
  change ((proj (rhoCoverWeylMap hconn hell.1 hP (φ (QuotientGroup.mk n)) x.1) : B) : D) =
    (iN n : D)⁻¹ * (proj x.1 : D) * iN n
  rw [coe_cartanIdentityComponentWeylEquiv_mk, rhoCoverWeylMap_mk]
  change ((rhoCoverWeylHom hI hell.1 hP (iN n) x.1).1.1 : D) =
    (iN n : D)⁻¹ * (proj x.1 : D) * iN n
  rw [coe_rhoCoverWeylHom, weylConjHom_apply, coe_cartanConj]
  rfl

private theorem proj_weylMap_mem_connectedComponent (j : J) (x : Btilde₀)
    (hx : proj x.1 ∈ connectedComponent (1 : B)) :
    proj (wh j x).1 ∈ connectedComponent (1 : B) := by
  obtain ⟨n, hn⟩ := QuotientGroup.mk_surjective (j : W)
  rw [coe_rhoCoverWeylMapOnIdentityComponent, ← hn, rhoCoverWeylMap_mk]
  change (rhoCoverWeylHom (connectedRealPointsInnerType A G R hconn) hell.1 hP n x.1).1.1 ∈ _
  rw [coe_rhoCoverWeylHom, weylConjHom_apply]
  change R.cartanConj 𝔥 n (proj x.1) ∈ connectedComponent (1 : B)
  simpa only [map_one] using (R.continuous_cartanConj n).mapsTo_connectedComponent (1 : B) hx

private theorem rhoCoverWeylMapOnIdentityComponent_mul_apply (j k : J) (x : Btilde₀) :
    wh (j * k) x = wh k (wh j x) :=
  Subtype.ext (rhoCoverWeylMap_mul hconn hell.1 hP j k x.1)

private theorem signature_mul_self (j : J) : ε j * ε j = 1 := by
  unfold cartanWeylSignature imaginarySignature
  rw [← mul_pow]
  simp

/-- The alternant over the Weyl classes represented in the identity component of `⁰G`. -/
def rhoCoverWeylAlternantOnIdentityComponent (η : Btilde₀ →* ℂˣ) (x : Btilde₀) : ℂ :=
  ∑ᶠ j : J, ε j * (η (wh j x) : ℂ)

private theorem eq_mul_alternant_of_equivariance {M V : Type*} [Group M] [Fintype M] [Fintype V]
    (e g : M → ℂ) (he : ∀ j k, e (j * k) = e j * e k) (hsq : ∀ j, e j * e j = 1)
    (i : V → M) (d : V → ℂ) (a f : ℂ)
    (hf : ∀ j : M, f = a * ∑ w : V, d w * (e j * g (j * i w))) :
    f = ((Fintype.card M : ℂ)⁻¹ * a * ∑ w : V, d w * e (i w)) * ∑ j : M, e j * g j := by
  let alt := ∑ j : M, e j * g j
  have hsum (k : M) : (∑ j : M, e j * g (j * k)) = e k * alt := by
    dsimp only [alt]
    rw [Finset.mul_sum, ← Equiv.sum_comp (Equiv.mulRight k) (fun j => e k * (e j * g j))]
    refine Finset.sum_congr rfl fun j _ => ?_
    change _ = e k * (e (j * k) * g (j * k))
    rw [he, ← mul_assoc, mul_left_comm (e k), hsq, mul_one]
  have havg : (Fintype.card M : ℂ) * f = a * (∑ w : V, d w * e (i w)) * alt := by
    calc
      _ = ∑ _ : M, f := by simp
      _ = ∑ j : M, a * ∑ w : V, d w * (e j * g (j * i w)) :=
        Finset.sum_congr rfl fun j _ => hf j
      _ = a * ∑ w : V, (d w * e (i w)) * alt := by
        rw [← Finset.mul_sum, Finset.sum_comm]
        apply congrArg (a * ·)
        refine Finset.sum_congr rfl fun w _ => ?_
        rw [← Finset.mul_sum, hsum, mul_assoc]
      _ = _ := by rw [← Finset.sum_mul, ← mul_assoc]
  have hcard : (Fintype.card M : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  calc
    f = (Fintype.card M : ℂ)⁻¹ * ((Fintype.card M : ℂ) * f) := by
      rw [← mul_assoc, inv_mul_cancel₀ hcard, one_mul]
    _ = _ := by rw [havg, ← mul_assoc, ← mul_assoc]

set_option maxHeartbeats 1200000 in
/-- The compact Cartan formula gives an alternant on regular lifts of the Cartan identity
component. The averaging uses conjugation invariance of the character on regular elements. -/
theorem exists_identityComponentCartanAlternant_of_compactCartanFormula
    {lam : 𝔱 →ₗ[ℝ] ℂ} {Δ : Set (𝔱 →ₗ[ℝ] ℂ)} (hΔ : (S).IsPositiveSystem 𝔱 Δ)
    {θ : (S).zeroGroup → ℂ}
    (hθ : ∀ (n y : H), (S).IsRegular y → θ (point (n⁻¹ * y * n)) = θ (point y))
    (hformula : (S).IsCompactCartanCharacterFormula 𝔱 lam Δ θ) :
    ∃ (η : Btilde₀ →* ℂˣ) (c : ℂ), Continuous η ∧
      η ⟨rhoCoverSign R 𝔥 P, rhoCoverSign_mem_rhoCoverOnIdentityComponent⟩ = -1 ∧
      ∀ x : Btilde₀, x.1 ∈ reg → proj x.1 ∈ connectedComponent (1 : B) →
        den x.1 * θ (point (p x)) = c * rhoCoverWeylAlternantOnIdentityComponent hconn hell hP η x := by
  classical
  obtain ⟨Q, hQ, hΔQ⟩ := R.exists_cartanPositiveSystem_identityComponent hI hell hP hΔ
  obtain ⟨ξ, d, ζ, hξc, hξd, hζ, hf⟩ := hformula
  let η := liftIdentityComponentCartanCharacter (P := P) hI hell Q (ξ 1)
  let a := (-1 : ℂ) ^ ((Module.finrank ℝ (S).pSpace -
    Module.finrank ℝ (S).lieSplitComponent) / 2)
  let b := (-1 : ℂ) ^ (Q \ P).card
  have hb : b * b = 1 := by
    dsimp only [b]
    rw [← mul_pow]
    simp
  let f (x : Btilde₀) := den x.1 * θ (point (p x))
  let : Finite W := R.finite_cartanWeylGroup_of_thetaStable hI hell.1
  let : Fintype J := Fintype.ofFinite J
  let : Finite W₁ := Finite.of_injective φ (φ).injective
  let : Fintype W₁ := Fintype.ofFinite W₁
  have hreg (x : Btilde₀) (hx : x.1 ∈ reg) : (S).IsRegular (p x) :=
    coe_rhoCoverCompactCartanProjection hI hell.1.1 x ▸
      isRegular_rhoCoverCompactCartanProjection hI hconn hell hP x hx
  have hraw (x : Btilde₀) (hx : x.1 ∈ reg) :
      f x = (a * b) * ∑ w : W₁, d w *
        (liftIdentityComponentCartanCharacter hI hell Q (ξ w) x : ℂ) := by
    let z : ℂ := (x.1.1.2 * R.rhoShiftCharacter 𝔥 P Q (proj x.1) : ℂˣ)
    let F := ∏ᶠ α ∈ Δ, (1 - (ζ α (π x) : ℂ))
    have hF : θ (point (p x)) * F = a * ∑ w : W₁, d w * (ξ w (π x) : ℂ) := by
      have hxT : p x ∈ T := coe_rhoCoverCompactCartanProjection hI hell.1.1 x ▸ (π x).2
      have ht : (⟨p x, hxT⟩ : T) = π x :=
        Subtype.ext (coe_rhoCoverCompactCartanProjection hI hell.1.1 x).symm
      have h := hf (point (p x)) hxT (hreg x hx)
      change θ (point (p x)) * ∏ᶠ α ∈ Δ, (1 - (ζ α ⟨p x, hxT⟩ : ℂ)) =
        a * ∑ᶠ w : W₁, d w * (ξ w ⟨p x, hxT⟩ : ℂ) at h
      simpa only [F, ht, finsum_eq_sum_of_fintype] using h
    have hden : z * F = b * den x.1 := by
      dsimp only [F]
      rw [R.identityComponent_rootCharacter_prod hI 𝔥 hell.1 hQ hΔQ ζ hζ,
        cartanIdentityComponentInclusion_rhoCoverCompactCartanProjection]
      have he := weylDenominator_rhoCoverTransferMap
        (daggerLie_mem_of_isThetaStableCartan hell.1) hP hQ x.1
      dsimp only [z]
      rw [rhoShiftCharacter_apply]
      exact he
    have hsum : z * (∑ w : W₁, d w * (ξ w (π x) : ℂ)) =
        ∑ w : W₁, d w * (liftIdentityComponentCartanCharacter hI hell Q (ξ w) x : ℂ) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun w _ => ?_
      rw [liftIdentityComponentCartanCharacter_apply, Units.val_mul]
      exact mul_left_comm _ _ _
    calc
      f x = b * (b * den x.1) * θ (point (p x)) := by
        rw [← mul_assoc, hb, one_mul]
      _ = b * (z * (θ (point (p x)) * F)) := by rw [← hden]; ring
      _ = _ := by rw [hF, mul_left_comm z a, hsum, ← mul_assoc, mul_comm b a]
  have hdiff (n : N₁) :=
    (hξd n (fun _ hx => R.adjoint_mem_identityComponentCartan hI hconn hell n hx)
      (fun _ hx => R.adjoint_inv_mem_identityComponentCartan hI hconn hell n hx)).1
  have hdiff₁ : (S).IsCharacterDifferential 𝔱 (ξ 1) (lam - rho Δ) := by
    have he : (S).weylAct 𝔱 (1 : N₁)
        (fun _ hx => R.adjoint_inv_mem_identityComponentCartan hI hconn hell (1 : N₁) hx) lam =
        lam := by
      ext X
      rw [weylAct_apply]
      congr 1
      apply Subtype.ext
      simp
    simpa only [he, QuotientGroup.mk_one] using hdiff (1 : N₁)
  have hexp (x : Btilde₀) (hx : x.1 ∈ reg) (hx₀ : proj x.1 ∈ connectedComponent (1 : B)) :
      f x = (a * b) * ∑ w : W₁, d w * (η (wh (φ w) x) : ℂ) := by
    rw [hraw x hx]
    congr 1
    refine Finset.sum_congr rfl fun w _ => ?_
    obtain ⟨n, rfl⟩ := QuotientGroup.mk_surjective w
    rw [liftIdentityComponentCartanCharacter_eq_weylMap_of_connectedComponent
      hI hconn hell hP hQ hΔQ n hdiff₁ (hdiff n) x hx₀]
  have hequiv (x : Btilde₀) (hx : x.1 ∈ reg) (j : J) :
      f (wh j x) = ε j * f x := by
    obtain ⟨n, hn⟩ := QuotientGroup.mk_surjective ((φ).symm j)
    have hj : φ (QuotientGroup.mk n) = j := (congrArg (φ : W₁ → J) hn).trans ((φ).apply_symm_apply j)
    have hval : θ (point (p (wh j x))) = θ (point (p x)) := by
      rw [← hj, projection_weylMap_of_compactNormalizer]
      exact hθ (n : H) (p x) (hreg x hx)
    dsimp only [f]
    rw [hval, coe_rhoCoverWeylMapOnIdentityComponent,
      weylDenominator_rhoCoverWeylMap hconn hell.1 hP
        (fun _ hα => isImaginaryCartanRoot_of_isEllipticCartan hell hα), mul_assoc]
  refine ⟨η, (Fintype.card J : ℂ)⁻¹ * (a * b) * (∑ w : W₁, d w * ε (φ w)),
    continuous_liftIdentityComponentCartanCharacter (Q := Q) hI hell _ (hξc 1),
    liftIdentityComponentCartanCharacter_sign (Q := Q) hI hell _, ?_⟩
  intro x hx hx₀
  rw [rhoCoverWeylAlternantOnIdentityComponent, finsum_eq_sum_of_fintype]
  let e (j : J) := ε j
  let g (j : J) : ℂ := (η (wh j x) : ℂ)
  have hterm (j : J) :
      f x = (a * b) * ∑ w : W₁, d w * (e j * g (j * φ w)) := by
    let y := wh j x
    have hy : y.1 ∈ reg := rhoCoverWeylMap_mem_regular hconn hell.1 hP j (x := x.1) hx
    have hy₀ : proj y.1 ∈ connectedComponent (1 : B) :=
      proj_weylMap_mem_connectedComponent hconn hell hP j x hx₀
    calc
      f x = ε j * f y := by
        change f x = ε j * f (wh j x)
        rw [hequiv x hx j, ← mul_assoc, signature_mul_self hconn hell j, one_mul]
      _ = _ := by
        rw [hexp y hy hy₀, mul_left_comm (ε j) (a * b), Finset.mul_sum]
        apply congrArg ((a * b) * ·)
        refine Finset.sum_congr rfl fun w _ => ?_
        exact (mul_left_comm (ε j) (d w) _).trans
          (congrArg (fun z : Btilde₀ => d w * (ε j * (η z : ℂ)))
            (rhoCoverWeylMapOnIdentityComponent_mul_apply hconn hell hP j (φ w) x).symm)
  exact eq_mul_alternant_of_equivariance e g
    (fun j k => cartanWeylSignature_mul hconn hell.1 hP j k)
    (signature_mul_self hconn hell) φ d (a * b) (f x) hterm

end Langlands.RealReductive.RealReductiveGroup
