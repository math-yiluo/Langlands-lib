import Langlands.Representation.RealReductive.Bridge.HarrisIdentityComponentDescentStatement
import Langlands.Representation.RealReductive.Bridge.HarrisIdentityComponentWeyl
import Langlands.Representation.RealReductive.Bridge.HarrisIdentityComponentDiagonalRegular
import Langlands.Representation.RealReductive.Bridge.HarrisIdentityComponentSign

/-! # Harish-Chandra's compact Cartan formula in diagonal Harris coordinates -/

noncomputable section

open Algebra NumberField
open scoped Classical TensorProduct BigOperators

set_option autoImplicit false
set_option quotPrecheck false

namespace Langlands.RealReductive.Bridge

open Langlands.Shimura Langlands.Shimura.KottwitzReal
open SimilitudeAmbient
open RealReductiveGroup (rho)

attribute [local instance 100] LieRing.ofAssociativeRing

universe u v w

variable {E : Type u} {F : Type v} {A : Type w}
  [Field E] [NumberField E] [NumberField.IsTotallyReal E]
  [Field F] [NumberField F] [NumberField.IsTotallyComplex F]
  [Algebra E F] [IsQuadraticExtension E F]
  [Ring A] [Algebra E A] [Algebra F A] [IsScalarTower E F A]
  [Algebra ℚ A] [IsScalarTower ℚ E A]
  {n : ℕ} (D : CentralSimpleUnitaryData E F A n)
  {Φ : (E →+* ℝ) → (F →+* ℂ)} (C : HarrisSignatureCharts D.toSecondKindInvolution n Φ)

local notation "I" => (E →+* ℝ)
local notation "B" => SimilitudeAmbient A
local notation "R°" => (harrisSimilitude D C).identityComponent
local notation "S°" => (R°).zeroReductive (isInnerType_harrisIdentityComponent D C)
local notation "Z" => (R°).zeroGroup
local notation "𝔱" => harrisIdentityComponentTorus D C
local notation "T" => (S°).compactCartanSubgroup 𝔱
local notation "N" => weylNormalizer (Subgroup.connectedComponentOfOne Z) T
local notation "K" => harrisSignatureWeylSubgroup C.distinguished (Nat.zero_lt_of_lt D.rank_gt_one)
local notation "cEquiv" => harrisIdentityComponentComplexLieEquiv D C
local notation "coeff" => harrisIdentityComponentTorusCoefficients D C
local notation "angles" => harrisIdentityComponentAngles D C
local notation "form" => harrisIdentityComponentTorusForm D C
local notation "root" => harrisIdentityComponentRoot D C
local notation:max "P" g:max => pointMatrices D C (g : Z).1.1

section Coordinates

variable [Module.Finite ℚ A] [Fintype (E →+* ℝ)]

private theorem positiveRootsOfForm_eq {lam : 𝔱 →ₗ[ℝ] ℂ}
    {Δ : Set (𝔱 →ₗ[ℝ] ℂ)} (hΔ : (S°).IsPositiveSystem 𝔱 Δ)
    (hdom : (S°).IsDominant 𝔱 Δ lam) (hreg : (S°).IsRegularParameter 𝔱 lam) :
    (S°).positiveRootsOfForm 𝔱 lam = Δ := by
  have hpair (τ : I) (a b : Fin n) :
      0 < (S°).rootPairing 𝔱 lam (root τ a b) ↔ coeff lam τ b < coeff lam τ a := by
    have hn : 0 < n := Nat.zero_lt_of_lt D.rank_gt_one
    have hκ : 0 < 2 * (n : ℝ) := by positivity
    change _ ↔ (lam (harrisIdentityComponentAngleBasis D C τ b)).im <
      (lam (harrisIdentityComponentAngleBasis D C τ a)).im
    rw [rootPairing_harrisIdentityComponentRoot D C, div_pos_iff_of_pos_right hκ, sub_pos]
  ext α
  constructor
  · rintro ⟨hα, hp⟩
    obtain ⟨τ, a, b, _, rfl⟩ := (isRoot_harrisIdentityComponentTorus_iff D C α).mp hα
    exact (harrisIdentityComponentRoot_mem_positiveSystem_iff D C hΔ hdom hreg τ a b).mpr
      ((hpair τ a b).mp hp)
  · intro ha
    have hα := RealReductiveGroup.IsPositiveSystem.isRoot (S°) 𝔱 hΔ ha
    obtain ⟨τ, a, b, hab, rfl⟩ := (isRoot_harrisIdentityComponentTorus_iff D C α).mp hα
    exact ⟨(isRoot_harrisIdentityComponentTorus_iff D C _).mpr ⟨τ, a, b, hab, rfl⟩,
      (hpair τ a b).mpr
        ((harrisIdentityComponentRoot_mem_positiveSystem_iff D C hΔ hdom hreg τ a b).mp ha)⟩

private def shiftedWeight {ι : Type u} (lamH : ι → Fin n → ℝ)
    (p : ι → Equiv.Perm (Fin n)) : ι → Fin n → ℝ :=
  fun τ a => lamH τ ((p τ).symm a) - harrisPositiveHalfSum lamH τ a

private theorem shiftedWeight_integral {ι : Type u} {lamH : ι → Fin n → ℝ}
    (hinj : ∀ τ, Function.Injective (lamH τ))
    (hint : ∀ τ a, ∃ m : ℤ, lamH τ a = (m : ℝ) + (((n : ℝ) - 1) / 2 - (a.val : ℝ)))
    (p : ι → Equiv.Perm (Fin n)) (τ : ι) (a : Fin n) :
    ∃ m : ℤ, shiftedWeight lamH p τ a = (m : ℝ) := by
  choose s hs using fun υ => exists_perm_strictAnti_comp (lamH υ) (hinj υ)
  have hs' : ∀ υ i j, lamH υ (s υ j) < lamH υ (s υ i) ↔ i < j :=
    fun υ _ _ => StrictAnti.lt_iff_gt (f := lamH υ ∘ s υ) (hs υ)
  let j := (s τ).symm a
  let b := (p τ).symm a
  have hδ := harrisPositiveHalfSum_apply_perm lamH s hs' τ j
  change harrisPositiveHalfSum lamH τ (s τ ((s τ).symm a)) =
    ((n : ℝ) - 1) / 2 - (j.val : ℝ) at hδ
  rw [Equiv.apply_symm_apply] at hδ
  obtain ⟨m, hm⟩ := hint τ b
  refine ⟨m + (j.val : ℤ) - (b.val : ℤ), ?_⟩
  change lamH τ b - harrisPositiveHalfSum lamH τ a = _
  rw [hm, hδ]
  push_cast
  ring

private theorem character_value_of_integral_weight {μ : I → Fin n → ℝ} (ξ : T →* ℂˣ)
    (hξ : (S°).IsCharacterDifferential 𝔱 ξ (form μ))
    (hμ : ∀ τ a, ∃ m : ℤ, μ τ a = (m : ℝ)) (b : T) (d : I → Fin n → ℂˣ)
    (hd : ∀ τ, P b.val τ = Matrix.diagonal (fun a => (d τ a : ℂ))) :
    (ξ b : ℂ) = harrisTorusCharacter μ (fun τ a => (d τ a : ℂ)) := by
  obtain ⟨t, ht⟩ := harrisIdentityComponent_exists_exp_angles D C b.val
    (fun τ => (hd τ).symm ▸ Matrix.isDiag_diagonal _)
  rw [hξ (angles t) b ht.symm, harrisIdentityComponentTorusForm_apply D C,
    harrisTorusCharacter, Complex.exp_sum]
  refine Finset.prod_congr rfl fun τ _ => ?_
  rw [Complex.exp_sum]
  refine Finset.prod_congr rfl fun a _ => ?_
  obtain ⟨m, hm⟩ := hμ τ a
  have he := harrisIdentityComponent_exp_angles D C t τ
  rw [ht, hd τ] at he
  have ha := congrArg (fun Q : Matrix (Fin n) (Fin n) ℂ => Q a a) he
  simp only [Matrix.diagonal_apply_eq] at ha
  rw [harrisIdentityComponentAngles_matrices D C, Matrix.diagonal_apply_eq, hm,
    Complex.ofReal_intCast, Complex.exp_int_mul, Complex.cpow_intCast, ← ha]

omit [Fintype (E →+* ℝ)] in
private theorem negative_root_character_value (b : T) (d : I → Fin n → ℂˣ)
    (hd : ∀ τ, P b.val τ = Matrix.diagonal (fun a => (d τ a : ℂ)))
    (τ : I) (i j : Fin n) (z : ℂˣ)
    (hz : ∀ Y ∈ (S°).rootSpace 𝔱 (-(root τ i j)),
      (S°).complexAdjoint b.val Y = (z : ℂ) • Y) :
    (z : ℂ) = (d τ j : ℂ) / (d τ i : ℂ) := by
  let Y := harrisIdentityComponentRootVector D C τ j i
  have hneg : -(root τ i j) = root τ j i :=
    LinearMap.ext fun X => by simp only [LinearMap.neg_apply, harrisIdentityComponentRoot_apply,
      neg_sub]
  have hY : Y ∈ (S°).rootSpace 𝔱 (-(root τ i j)) :=
    hneg.symm ▸ harrisIdentityComponentRootVector_mem D C τ j i
  have hYmat : cEquiv Y τ = Matrix.single j i 1 := by
    simp [Y, harrisIdentityComponentRootVector]
  have h₁ := pointMatrices_mul_inv D C b.val.1.1 τ
  change P b.val τ * P (b.val⁻¹) τ = 1 at h₁
  rw [hd τ] at h₁
  have hi := congrArg (fun Q : Matrix (Fin n) (Fin n) ℂ => Q i i) h₁
  rw [Matrix.diagonal_mul, Matrix.one_apply_eq] at hi
  have hi' : P (b.val⁻¹) τ i i = (d τ i : ℂ)⁻¹ := by
    apply mul_left_cancel₀ (Units.ne_zero (d τ i))
    rw [hi, mul_inv_cancel₀ (Units.ne_zero (d τ i))]
  have h := congrArg (fun X => cEquiv X τ j i) (hz Y hY)
  change cEquiv ((S°).complexAdjoint b.val Y) τ j i = cEquiv ((z : ℂ) • Y) τ j i at h
  rw [harrisIdentityComponent_complexAdjoint_matrices D C, map_smul] at h
  change (P b.val τ * cEquiv Y τ * P (b.val⁻¹) τ) j i =
    (z : ℂ) * cEquiv Y τ j i at h
  rw [hYmat, mul_assoc, hd τ, Matrix.diagonal_mul, Matrix.single_mul_apply_same,
    hi', Matrix.single_apply, ite_eq_left (by simp), one_mul, mul_one] at h
  exact h.symm.trans (div_eq_mul_inv _ _).symm

private theorem positiveRootProduct_value {lam : 𝔱 →ₗ[ℝ] ℂ}
    (b : T) (d : I → Fin n → ℂˣ) (hd : ∀ τ, P b.val τ = Matrix.diagonal (fun a => (d τ a : ℂ)))
    (hroots : (S°).positiveRootsOfForm 𝔱 lam =
      harrisIdentityComponentRootAt D C '' ↑(harrisPositiveRootIndices (coeff lam)))
    (ζ : (𝔱 →ₗ[ℝ] ℂ) → T →* ℂˣ)
    (hζ : ∀ α ∈ (S°).positiveRootsOfForm 𝔱 lam, ∀ b' : T,
      ∀ Y ∈ (S°).rootSpace 𝔱 (-α), (S°).complexAdjoint b'.val Y = (ζ α b' : ℂ) • Y) :
    (∏ᶠ α ∈ (S°).positiveRootsOfForm 𝔱 lam, (1 - (ζ α b : ℂ))) =
      harrisPositiveRootProduct (coeff lam) (fun τ a => (d τ a : ℂ)) := by
  rw [hroots, finprod_mem_image (harrisIdentityComponentRootAt_injOn D C (coeff lam)),
    finprod_mem_coe_finset]
  calc
    _ = ∏ p ∈ harrisPositiveRootIndices (coeff lam),
        (1 - (d p.1 p.2.2 : ℂ) / (d p.1 p.2.1 : ℂ)) := by
      refine Finset.prod_congr rfl ?_
      rintro ⟨τ, i, j⟩ hp
      have hr : root τ i j ∈ (S°).positiveRootsOfForm 𝔱 lam :=
        hroots.symm ▸ Set.mem_image_of_mem (harrisIdentityComponentRootAt D C) hp
      change 1 - (ζ (root τ i j) b : ℂ) = 1 - (d τ j : ℂ) / (d τ i : ℂ)
      rw [negative_root_character_value D C b d hd τ i j _ (hζ _ hr b)]
    _ = _ := by
      rw [harrisPositiveRootIndices, Finset.prod_filter, Fintype.prod_prod_type]
      simp only [Fintype.prod_prod_type, harrisPositiveRootProduct]

private theorem positiveRootProduct_ne_zero {ι : Type u} [Fintype ι] (l : ι → Fin n → ℝ)
    (d : ι → Fin n → ℂˣ) (hd : ∀ τ, Function.Injective (d τ)) :
    harrisPositiveRootProduct l (fun τ a => (d τ a : ℂ)) ≠ 0 := by
  unfold harrisPositiveRootProduct
  refine Finset.prod_ne_zero_iff.mpr fun τ _ => Finset.prod_ne_zero_iff.mpr fun i _ =>
    Finset.prod_ne_zero_iff.mpr fun j _ => ?_
  split_ifs with h
  · intro hz
    have he := (div_eq_iff (Units.ne_zero (d τ i))).mp (sub_eq_zero.mp hz).symm
    rw [one_mul] at he
    have hij := hd τ (Units.ext he)
    exact (ne_of_lt h) (congrArg (l τ) hij)
  · exact one_ne_zero

set_option maxHeartbeats 1500000 in
private theorem diagonal_character_value {lam : 𝔱 →ₗ[ℝ] ℂ}
    (hlam : (S°).IsHarishChandraParameter 𝔱 lam) (hreg : (S°).IsRegularParameter 𝔱 lam)
    (Θ : Z → ℂ) (hΘ : (S°).IsDiscreteSeriesCharacterFormula 𝔱 lam (fun z => Θ z))
    (g : Z) (d : I → Fin n → ℂˣ) (hd : ∀ τ, Function.Injective (d τ))
    (hg : ∀ τ, P g τ = Matrix.diagonal (fun a => (d τ a : ℂ))) :
    Θ g = (-1 : ℂ) ^ (n - 1) *
      (∑ k : K, harrisWeylSign ℂ k.val *
        harrisTorusCharacter (shiftedWeight (coeff lam) k.val) (fun τ a => (d τ a : ℂ))) /
      harrisPositiveRootProduct (coeff lam) (fun τ a => (d τ a : ℂ)) := by
  obtain ⟨hw, hinj, hint⟩ := harrisIdentityComponent_parameter_coordinates D C hlam hreg
  obtain ⟨Δ, hΔ, hdom, _⟩ := hlam
  have hpos := positiveRootsOfForm_eq D C hΔ hdom hreg
  have hroots := hpos.trans (harrisIdentityComponentPositiveRoots_eq_image D C hΔ hdom hreg)
  have hρ : rho ((S°).positiveRootsOfForm 𝔱 lam) = form (harrisPositiveHalfSum (coeff lam)) :=
    (congrArg rho hpos).trans (rho_harrisIdentityComponentTorus D C hΔ hdom hreg)
  have hform : lam = form (coeff lam) := LinearMap.ext fun X =>
    (hw X).trans (harrisIdentityComponentTorusForm_apply D C (coeff lam) X).symm
  have hgT : g ∈ T := (mem_harrisIdentityComponent_compactCartanSubgroup_iff D C g).mpr
    (fun τ => (hg τ).symm ▸ Matrix.isDiag_diagonal _)
  let b : T := ⟨g, hgT⟩
  have hb (τ : I) : P b.val τ = Matrix.diagonal (fun a => (d τ a : ℂ)) := hg τ
  have hgReg := harrisIdentityComponent_isRegular_of_diagonal D C g
    (fun τ a => (d τ a : ℂ)) (fun τ i j h => hd τ (Units.ext h)) hg
  obtain ⟨ξ, s, ζ, _, hs, hζ, hformula⟩ := hΘ
  let q := harrisIdentityComponentCompactWeylEquiv D C
  have hterm (k : K) :
      s (q.symm k) * (ξ (q.symm k) b : ℂ) =
        harrisWeylSign ℂ k.val *
          harrisTorusCharacter (shiftedWeight (coeff lam) k.val) (fun τ a => (d τ a : ℂ)) := by
    obtain ⟨u, hu⟩ := QuotientGroup.mk_surjective (q.symm k)
    have hk : q (QuotientGroup.mk u) = k := by rw [hu, MulEquiv.apply_symm_apply]
    have hperm : harrisIdentityComponentWeylPermutation D C u = k.val :=
      (harrisIdentityComponentCompactWeylEquiv_mk D C u).symm.trans (congrArg Subtype.val hk)
    have hu' : ∀ X ∈ 𝔱, (S°).adjoint u.val⁻¹ X ∈ 𝔱 :=
      harrisIdentityComponent_adjoint_mem_torus D C u⁻¹
    obtain ⟨hξ, hsign⟩ := hs u (harrisIdentityComponent_adjoint_mem_torus D C u) hu'
    have hdiff : (S°).weylAct 𝔱 u.val hu' lam - rho ((S°).positiveRootsOfForm 𝔱 lam) =
        form (shiftedWeight (coeff lam) k.val) := by
      rw [hρ, congrArg ((S°).weylAct 𝔱 u.val hu') hform,
        harrisIdentityComponent_weylAct_torusForm D C, hperm]
      refine LinearMap.ext fun X => ?_
      simp only [LinearMap.sub_apply, harrisIdentityComponentTorusForm_apply D C,
        shiftedWeight, Complex.ofReal_sub, sub_mul, Finset.sum_sub_distrib]
    rw [hdiff] at hξ
    have hv := character_value_of_integral_weight D C _ hξ
      (shiftedWeight_integral hinj hint k.val) b d hb
    rw [← hu, hv, hsign, harrisIdentityComponent_det_adjoint_torus D C, hperm]
  have hsum : (∑ᶠ w : (S°).compactWeylGroup 𝔱, s w * (ξ w b : ℂ)) =
      ∑ k : K, harrisWeylSign ℂ k.val *
        harrisTorusCharacter (shiftedWeight (coeff lam) k.val) (fun τ a => (d τ a : ℂ)) := by
    rw [← finsum_comp_equiv q.symm.toEquiv (f := fun w => s w * (ξ w b : ℂ)),
      finsum_eq_sum_of_fintype]
    exact Finset.sum_congr rfl fun k _ => hterm k
  have hprod := positiveRootProduct_value D C b d hb hroots ζ hζ
  have htop : (S°).zeroGroup = ⊤ :=
    identityComponent_zeroReductive_zeroGroup_eq_top D.rationalInvolution
      (D.realPositiveKottwitzHom C) (isInnerType_harrisIdentityComponent D C)
  let g₀ : (S°).zeroGroup := ⟨g, by
    rw [htop]
    exact Subgroup.mem_top g⟩
  have hf := hformula g₀ hgT hgReg
  change Θ g * (∏ᶠ α ∈ (S°).positiveRootsOfForm 𝔱 lam, (1 - (ζ α b : ℂ))) = _ at hf
  rw [hprod, harrisIdentityComponent_characterSignExponent D C, hsum] at hf
  exact (eq_div_iff (positiveRootProduct_ne_zero (coeff lam) d hd)).mpr hf

end Coordinates

/-- The multiplier-one Harris diagonal torus is compact Cartan, and the abstract
Harish-Chandra formula has the stated diagonal form on its regular points. -/
theorem harrisIdentityComponentTorusFormula : HarrisIdentityComponentTorusStatement.{u,v,w} D C := by
  let : Module.Finite ℚ A := D.finite_rat
  let : Fintype I := Fintype.ofFinite I
  refine ⟨isCompactCartan_harrisIdentityComponentTorus D C, ?_⟩
  intro lam hlam hreg
  obtain ⟨hw, hinj, hint⟩ := harrisIdentityComponent_parameter_coordinates D C hlam hreg
  refine ⟨coeff lam, hw, hinj, hint, ?_⟩
  intro Θ hΘ g d hd hg
  exact diagonal_character_value D C hlam hreg Θ hΘ
    ((harrisIdentityComponentZeroGroupEquiv D C).symm g) d hd hg

end Langlands.RealReductive.Bridge
