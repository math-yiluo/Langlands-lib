import Langlands.Representation.RealReductive.EllipticCartanConnectedFormula

/-! # Extending the Cartan identity-component numerator by central covariance -/

noncomputable section

open Langlands.LinearLieGroup Filter Set Topology

set_option autoImplicit false

namespace Langlands.RealReductive.RealReductiveGroup

open private zeroRangeEquiv from Langlands.Representation.RealReductive.Schwartz

attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local instance 50] moduleNormedRing moduleNormedAlgebra moduleNormedRing_completeSpace

universe u v

variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A] {G : Type v} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] {R : RealReductiveGroup A G} {𝔥 : LieSubalgebra ℝ R.lieAlgebra}
  {P : Finset (𝔥 →ₗ[ℝ] ℂ)} (hconn : R.IsConnectedRealPoints) (hell : R.IsEllipticCartan 𝔥)
  (hP : R.IsCartanPositiveSystem 𝔥 P) (hI : R.IsInnerType)

local notation "D" => R.zeroGroup
local notation "B" => R.cartanSubgroup 𝔥
local notation "ZB" => R.cartanCentralSubgroup 𝔥
local notation "Btilde" => R.rhoCover 𝔥 P
local notation "Btilde₀" => rhoCoverOnIdentityComponent R 𝔥 P
local notation "proj" => R.rhoCoverProjection 𝔥 P
local notation "wh" => rhoCoverWeylMapOnIdentityComponent hconn hell hP
local notation "reg" => R.rhoCoverRegularSet 𝔥 P
local notation "W" => R.cartanWeylGroup 𝔥
local notation "J" => cartanIdentityComponentWeylSubgroup R 𝔥
local notation "ε" => cartanWeylSignature hconn (And.left hell) (P := P)
local notation "alt" => rhoCoverWeylAlternantOnIdentityComponent hconn hell hP
local notation "liftZ" => rhoCoverCentralLift hI P

/-- The ρ-cover above the identity component of the Cartan subgroup. -/
def rhoCoverOnCartanIdentityComponent (R : RealReductiveGroup A G) (𝔥 : LieSubalgebra ℝ R.lieAlgebra)
    (P : Finset (𝔥 →ₗ[ℝ] ℂ)) : Subgroup (R.rhoCover 𝔥 P) :=
  (Subgroup.connectedComponentOfOne (R.cartanSubgroup 𝔥)).comap (R.rhoCoverProjection 𝔥 P)

local notation "C" => rhoCoverOnCartanIdentityComponent R 𝔥 P

/-- The lift over the Cartan identity component also lies over the norm-one group identity
component. -/
def rhoCoverCartanComponentInclusion : C →* Btilde₀ :=
  (C).subtype.codRestrict Btilde₀ fun x =>
    (continuous_subtype_val.mapsTo_connectedComponent (1 : B)) x.2

local notation "inc" => rhoCoverCartanComponentInclusion (R := R) (𝔥 := 𝔥) (P := P)

include hconn in
private theorem isOpen_cartanConnectedComponent (hh : R.IsCartanSubalgebra 𝔥) :
    IsOpen (connectedComponent (1 : B)) := by
  apply (Subgroup.connectedComponentOfOne B).isOpen_of_mem_nhds
  obtain ⟨N, hN, hNexp⟩ := (R.isAbelianLieSubgroup_cartanRange hconn hh).exists_nhds 1 zero_lt_one
  let e (x : B) := R.zeroGroupUnitsEquiv (x : D)
  have he : Continuous e := R.zeroGroupUnitsEquiv.continuous.comp continuous_subtype_val
  have heN : e ⁻¹' N ∈ 𝓝 (1 : B) :=
    he.tendsto' 1 1 R.zeroGroupUnitsEquiv.map_one hN
  refine Filter.mem_of_superset heN fun x hx => ?_
  obtain ⟨Y, hY, _, heY⟩ := hNexp (e x)
    ((R.zeroGroupUnitsEquiv_mem_cartanRangeSubgroup 𝔥 _).mpr x.2) hx
  change R.zeroLieAlgebraInclusion Y ∈ 𝔥 at hY
  let X : R.cartanZeroLieAlgebra 𝔥 :=
    ⟨(Y : A), Submodule.mem_inf.mpr ⟨⟨⟨R.zeroLieAlgebraInclusion Y, hY⟩, rfl⟩, Y.2⟩⟩
  change x ∈ connectedComponent (1 : B)
  rw [← R.range_cartanZeroExpToSubgroup hconn hh]
  refine ⟨X, Subtype.ext (R.zeroGroupUnitsEquiv.injective ?_)⟩
  change R.zeroGroupUnitsEquiv (R.cartanZeroExp 𝔥 X) = e x
  exact ((zeroRangeEquiv R).apply_symm_apply _).trans heY.symm

include hconn in
private theorem isOpen_rhoCoverOnCartanIdentityComponent (hh : R.IsCartanSubalgebra 𝔥) :
    IsOpen (C : Set Btilde) :=
  (isOpen_cartanConnectedComponent hconn hh).preimage (continuous_fst.comp continuous_subtype_val)

include hconn hell in
private theorem exists_centralLift_mul_rhoCoverCartanComponent (x : Btilde) :
    ∃ (z : ZB) (y : C), liftZ z * y.1 = x := by
  obtain ⟨z, hz, c, hc, hzc⟩ := exists_center_mul_of_mem_ellipticCartan hconn hI hell (proj x)
  let t := liftZ ⟨z, hz⟩
  have hproj : proj (t⁻¹ * x) = c := by
    rw [map_mul, map_inv, show proj t = z from rfl, ← hzc, inv_mul_cancel_left]
  have hy : t⁻¹ * x ∈ C := by
    change proj (t⁻¹ * x) ∈ connectedComponent (1 : B)
    exact hproj.symm ▸ hc
  exact ⟨⟨z, hz⟩, ⟨t⁻¹ * x, hy⟩, mul_inv_cancel_left t x⟩

include hconn hell in
private theorem exists_rhoCoverCharacter_of_cartanComponent (ω : ZB →* ℂˣ) (η : C →* ℂˣ)
    (hηc : Continuous η)
    (hηZ : ∀ (z : ZB) (hz : liftZ z ∈ C), η ⟨liftZ z, hz⟩ = ω z) :
    ∃ η' : Btilde →* ℂˣ, Continuous η' ∧
      η'.comp liftZ = ω ∧ η'.comp (C).subtype = η := by
  let mult := (rhoCoverCentralMultiplication (P := P) hI).comp ((MonoidHom.id ZB).prodMap inc)
  let prodChar := ω.coprod η
  have hmult (z : ZB) (x : C) : mult (z, x) = liftZ z * x.1 := rfl
  have hsurj : Function.Surjective mult := by
    intro x
    obtain ⟨z, y, he⟩ := exists_centralLift_mul_rhoCoverCartanComponent hconn hell hI x
    exact ⟨(z, y), (hmult z y).trans he⟩
  have hk : mult.ker ≤ prodChar.ker := by
    rintro ⟨z, x⟩ hx
    have he : liftZ z * x.1 = 1 := MonoidHom.mem_ker.mp hx
    have hl := eq_inv_of_mul_eq_one_left he
    have hz : liftZ z ∈ C := hl.symm ▸ (C).inv_mem x.2
    have h := hηZ z hz
    rw [show (⟨liftZ z, hz⟩ : C) = x⁻¹ from Subtype.ext hl, map_inv] at h
    exact MonoidHom.mem_ker.mpr (by change ω z * η x = 1; rw [← h, inv_mul_cancel])
  let η' := mult.liftOfSurjective hsurj ⟨prodChar, hk⟩
  have he (z : ZB) (x : C) : η' (liftZ z * x.1) = ω z * η x :=
    (hmult z x) ▸ mult.liftOfRightInverse_comp_apply _ (Function.rightInverse_surjInv hsurj) _ (z, x)
  have hz : η'.comp liftZ = ω := by
    apply MonoidHom.ext
    intro z
    simpa only [MonoidHom.comp_apply, Subgroup.coe_one, map_one, mul_one] using he z 1
  have hx : η'.comp (C).subtype = η := by
    apply MonoidHom.ext
    intro x
    simpa only [MonoidHom.comp_apply, Subgroup.subtype_apply, map_one, one_mul] using he 1 x
  refine ⟨η', continuous_of_continuousAt_one η' ?_, hz, hx⟩
  have hsmall : ContinuousAt (η' ∘ Subtype.val) (1 : C) := by
    change ContinuousAt (η'.comp (C).subtype) (1 : C)
    rw [hx]
    exact hηc.continuousAt
  exact (isOpen_rhoCoverOnCartanIdentityComponent (P := P) hconn hell.1.1).isOpenEmbedding_subtypeVal
    |>.continuousAt_iff.mp hsmall

private theorem weylMap_mem_rhoCoverOnCartanIdentityComponent (j : J) {x : Btilde}
    (hx : x ∈ C) : rhoCoverWeylMap hconn hell.1 hP j x ∈ C := by
  obtain ⟨n, hn⟩ := QuotientGroup.mk_surjective (j : W)
  rw [← hn, rhoCoverWeylMap_mk]
  change ((rhoCoverWeylHom (connectedRealPointsInnerType A G R hconn) hell.1 hP n x).1.1) ∈
    connectedComponent (1 : B)
  rw [coe_rhoCoverWeylHom, weylConjHom_apply]
  change R.cartanConj 𝔥 n (proj x) ∈ connectedComponent (1 : B)
  exact map_one (R.cartanConj 𝔥 n) ▸ (R.continuous_cartanConj n).mapsTo_connectedComponent (1 : B) hx

private theorem alternant_centralLift_mul (η : Btilde₀ →* ℂˣ)
    (z : ZB) (hz : liftZ z ∈ Btilde₀) (x : Btilde₀) :
    alt η (⟨liftZ z, hz⟩ * x) = (η ⟨liftZ z, hz⟩ : ℂ) * alt η x := by
  let z₀ : Btilde₀ := ⟨liftZ z, hz⟩
  have hfixed (j : J) : wh j z₀ = z₀ :=
    Subtype.ext (rhoCoverWeylMap_centralLift hconn hell.1 hP j z)
  let : Finite W := R.finite_cartanWeylGroup_of_thetaStable hI hell.1
  let : Fintype J := Fintype.ofFinite J
  change alt η (z₀ * x) = (η z₀ : ℂ) * alt η x
  simp only [rhoCoverWeylAlternantOnIdentityComponent, map_mul, hfixed, Units.val_mul,
    finsum_eq_sum_of_fintype, Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => mul_left_comm _ _ _

set_option maxHeartbeats 1200000 in
/-- Extend a subgroup alternant from regular lifts of `B⁰` to the lifts of `B ∩ (⁰G)⁰`,
using central covariance of the numerator. The extended alternant has a continuous genuine
character on that restricted cover. -/
theorem exists_identityComponentCartanAlternant_of_central_covariance
    {f : Btilde₀ → ℂ} (ω : ZB →* ℂˣ)
    (hfZ : ∀ (z : ZB) (hz : liftZ z ∈ Btilde₀) (x : Btilde₀), x.1 ∈ reg →
      f (⟨liftZ z, hz⟩ * x) = (ω z : ℂ) * f x)
    (η : Btilde₀ →* ℂˣ) (hηc : Continuous η)
    (hηs : η ⟨rhoCoverSign R 𝔥 P, rhoCoverSign_mem_rhoCoverOnIdentityComponent⟩ = -1)
    (c : ℂ) (hf : ∀ x : Btilde₀, x.1 ∈ reg → proj x.1 ∈ connectedComponent (1 : B) →
      f x = c * alt η x) :
    ∃ (η' : Btilde₀ →* ℂˣ) (c' : ℂ), Continuous η' ∧
      η' ⟨rhoCoverSign R 𝔥 P, rhoCoverSign_mem_rhoCoverOnIdentityComponent⟩ = -1 ∧
      ∀ x : Btilde₀, x.1 ∈ reg → f x = c' * alt η' x := by
  let ηC := η.comp inc
  have hsplit (x : Btilde₀) (hx : x.1 ∈ reg) :
      ∃ (z : ZB) (hz : liftZ z ∈ Btilde₀) (y : C), y.1 ∈ reg ∧
        x = ⟨liftZ z, hz⟩ * inc y := by
    obtain ⟨z, y, he⟩ := exists_centralLift_mul_rhoCoverCartanComponent hconn hell hI x.1
    have hz : liftZ z ∈ Btilde₀ := by
      have h : liftZ z = x.1 * y.1⁻¹ := by rw [← he, mul_inv_cancel_right]
      exact h.symm ▸ (Btilde₀).mul_mem x.2 ((Btilde₀).inv_mem (inc y).2)
    exact ⟨z, hz, y, (centralLift_mul_mem_rhoCoverRegularSet hI z y.1).mp (he.symm ▸ hx),
      (Subtype.ext he).symm⟩
  by_cases hn : ∃ y : C, y.1 ∈ reg ∧ f (inc y) ≠ 0
  · obtain ⟨y, hy, hny⟩ := hn
    have hηZ (z : ZB) (hz : liftZ z ∈ C) : ηC ⟨liftZ z, hz⟩ = ω z := by
      let z₀ : C := ⟨liftZ z, hz⟩
      have hz₁ : liftZ z ∈ Btilde₀ := (continuous_subtype_val.mapsTo_connectedComponent (1 : B)) hz
      have hincz : inc z₀ = (⟨liftZ z, hz₁⟩ : Btilde₀) := Subtype.ext rfl
      have hzy : (z₀ * y : C).1 ∈ reg := (centralLift_mul_mem_rhoCoverRegularSet hI z y.1).mpr hy
      have he : f (inc z₀ * inc y) = (ηC z₀ : ℂ) * f (inc y) := by
        have h := hf (inc (z₀ * y)) hzy (z₀ * y).2
        rw [map_mul] at h
        have ha := alternant_centralLift_mul hconn hell hP hI η z hz₁ (inc y)
        rw [← hincz] at ha
        rw [h, hf (inc y) hy y.2, ha]
        exact mul_left_comm _ _ _
      exact Units.ext (mul_right_cancel₀ hny
        (he.symm.trans (hincz.symm ▸ hfZ z hz₁ (inc y) hy)))
    have hinc : Continuous inc := continuous_induced_rng.2 continuous_subtype_val
    obtain ⟨η', hη'c, hη'z, hη'⟩ := exists_rhoCoverCharacter_of_cartanComponent hconn hell hI
      ω ηC (hηc.comp hinc) hηZ
    let η₀ := η'.comp (Btilde₀).subtype
    have hcompare (y : C) : alt η₀ (inc y) = alt η (inc y) := by
      unfold rhoCoverWeylAlternantOnIdentityComponent
      congr 1
      funext j
      let x := wh (j : J) (inc y)
      have hx : x.1 ∈ C := weylMap_mem_rhoCoverOnCartanIdentityComponent hconn hell hP j y.2
      exact congrArg (fun u : ℂˣ => ε (j : J) * (u : ℂ)) (DFunLike.congr_fun hη' ⟨x.1, hx⟩)
    refine ⟨η₀, c, hη'c.comp continuous_subtype_val, ?_, ?_⟩
    · have h := DFunLike.congr_fun hη' (⟨rhoCoverSign R 𝔥 P, (C).one_mem⟩ : C)
      exact h.trans hηs
    · intro x hx
      obtain ⟨z, hz, y, hy, rfl⟩ := hsplit x hx
      have hzη : η₀ ⟨liftZ z, hz⟩ = ω z := DFunLike.congr_fun hη'z z
      rw [hfZ z hz (inc y) hy, hf (inc y) hy y.2,
        alternant_centralLift_mul hconn hell hP hI η₀ z, hzη, hcompare, mul_left_comm]
  · refine ⟨η, 0, hηc, hηs, ?_⟩
    intro x hx
    obtain ⟨z, hz, y, hy, rfl⟩ := hsplit x hx
    have hzero : f (inc y) = 0 := by
      by_contra h
      exact hn ⟨y, hy, h⟩
    rw [hfZ z hz (inc y) hy, hzero, mul_zero, zero_mul]

end Langlands.RealReductive.RealReductiveGroup
