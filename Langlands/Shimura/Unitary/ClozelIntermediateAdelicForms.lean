import Langlands.Shimura.Unitary.ClozelAdelicScalarUnitaryIntersection
import Langlands.Automorphic.GroupSchemeAmbient
import Langlands.Representation.Smooth.SmallRealizationProof

/-! # Clozel's intermediate action on continuous adelic functions -/

noncomputable section

open CategoryTheory Opposite AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Shimura.CentralSimpleUnitaryData

open NumberField _root_.Algebra Langlands.GroupScheme Langlands.Global
open Langlands.Global.AdelicGroupPoints Representation

variable {E F A : Type} [Field E] [NumberField E] [IsTotallyReal E]
  [Field F] [NumberField F] [IsTotallyComplex F]
  [Algebra E F] [IsQuadraticExtension E F] [Ring A] [Algebra E A] [Algebra F A]
  [Algebra ℚ A] [IsScalarTower ℚ E A] [IsScalarTower ℚ F A]
  {n : ℕ} (D : CentralSimpleUnitaryData E F A n)

set_option quotPrecheck false
set_option maxHeartbeats 600000

local notation "R" => CommRingCat.of ℚ
local notation "G" => D.rationalGroupScheme
local notation "U" => D.rationalUnitaryGroupScheme
local notation "S₀" => (Gm (Spec R)).toGrp
local notation "S" => AlgebraInvolution.SchemeModel.scalarTorus D.rationalBasis D.rationalInvolution
local notation "Γ" => rationalSubgroup ℚ G
local notation "Sₐ" => AdelicGroupPoints ℚ S₀
local notation "Uₐ" => AdelicGroupPoints ℚ U
local notation "Gₐ" => AdelicGroupPoints ℚ G
local notation "J" => D.clozelIntermediateAdelicSubgroup
local notation "scalar" => AdelicGroupPoints.map ℚ S₀ G S
local notation "unitary" => AdelicGroupPoints.map ℚ U G D.rationalUnitaryInclusion
local notation "Bq" => CommAlgCat.of ℚ ℚ
local notation "scalarQ" => GroupScheme.affinePointsTarget S₀ S Bq
local notation "unitaryQ" => GroupScheme.affinePointsTarget U D.rationalUnitaryInclusion Bq

private theorem scalar_commute (a : Sₐ) (x : Gₐ) : Commute (scalar a) x := by
  have h := AlgebraInvolution.SchemeModel.scalarTorus_isCentral D.rationalBasis
    D.rationalInvolution
  exact commute_of_mem_center (h ((algSpec R).obj (op (CommAlgCat.of ℚ (Adeles ℚ)))) a) x

private def scalarPrincipalToIntermediate : Sₐ × Γ →* J where
  toFun p := D.clozelIntermediateProduct (p, 1)
  map_one' := Subtype.ext (by
    change scalar 1 * 1 * unitary 1 = 1
    simp only [map_one, mul_one])
  map_mul' p q := Subtype.ext (by
    change scalar (p.1 * q.1) * ((p.2 : Gₐ) * (q.2 : Gₐ)) * unitary 1 =
      (scalar p.1 * (p.2 : Gₐ) * unitary 1) * (scalar q.1 * (q.2 : Gₐ) * unitary 1)
    simp only [map_one, mul_one, map_mul]
    exact ((D.scalar_commute q.1 p.2).symm.mul_mul_mul_comm (scalar p.1) (q.2 : Gₐ)).symm)

/-- The unitary adelic group maps to the intermediate subgroup. -/
def clozelUnitaryToIntermediate : Uₐ →* J :=
  (unitary).toMonoidHom.codRestrict _ (fun u =>
    (show (unitary).toMonoidHom.range ≤ J from le_sup_right) ⟨u, rfl⟩)

local notation "l" => D.scalarPrincipalToIntermediate
local notation "i" => D.clozelUnitaryToIntermediate

@[simp] theorem clozelUnitaryToIntermediate_val (u : Uₐ) : (i u : Gₐ) = unitary u :=
  rfl

private theorem product_eq_mul (p : Sₐ × Γ) (u : Uₐ) :
    D.clozelIntermediateProduct (p, u) = l p * i u := by
  apply Subtype.ext
  change (scalar p.1 * (p.2 : Gₐ)) * unitary u =
    (scalar p.1 * (p.2 : Gₐ)) * unitary 1 * unitary u
  rw [map_one, mul_one]

private theorem unitaryToIntermediate_continuous : Continuous i :=
  (unitary).continuous.subtype_mk _

variable (χ : Sₐ →ₜ* ℂˣ)

local notation "σ" => Langlands.characterRepresentation (χ.toMonoidHom.comp (MonoidHom.fst Sₐ Γ))

/-- Continuous functions on the intermediate group, invariant on the left under
principal similitudes and transforming under scalar adeles by `χ`. -/
def clozelIntermediateContinuousSubrepresentation : Subrepresentation (coind l σ) where
  toSubmodule := (continuousSubmodule J ℂ ℂ).comap (coindV l σ).subtype
  apply_mem_toSubmodule g f hf := by
    change Continuous (fun x => f.val (x * g))
    exact hf.comp (continuous_id.mul continuous_const)

/-- The continuous covariance space on the intermediate group. -/
abbrev ClozelIntermediateContinuousFunctions :=
  (D.clozelIntermediateContinuousSubrepresentation χ).toSubmodule

/-- Right translation on continuous covariant functions on the intermediate group. -/
def clozelIntermediateContinuousRightAction :
    Representation ℂ J (D.ClozelIntermediateContinuousFunctions χ) :=
  (D.clozelIntermediateContinuousSubrepresentation χ).toRepresentation

/-- Continuous functions on the unitary adelic group with principal invariance
and the scalar character on the scalar-unitary intersection. -/
def clozelUnitaryCovariantFunctions : Submodule ℂ (Uₐ → ℂ) where
  carrier := {f | Continuous f ∧
    (∀ (q : RationalGroupPoints ℚ U) (x : Uₐ), f (rational ℚ U q * x) = f x) ∧
    (∀ (s : Sₐ) (u x : Uₐ), unitary u = scalar s → f (u * x) = (χ s : ℂ) * f x)}
  zero_mem' := by
    refine ⟨continuous_const, fun _ _ => rfl, fun _ _ _ _ => ?_⟩
    exact (mul_zero _).symm
  add_mem' := by
    intro f g hf hg
    refine ⟨hf.1.add hg.1, fun q x => ?_, fun s u x h => ?_⟩
    · change f (rational ℚ U q * x) + g (rational ℚ U q * x) = f x + g x
      rw [hf.2.1, hg.2.1]
    · change f (u * x) + g (u * x) = (χ s : ℂ) * (f x + g x)
      rw [hf.2.2 s u x h, hg.2.2 s u x h, mul_add]
  smul_mem' := by
    intro a f hf
    refine ⟨continuous_const.mul hf.1, fun q x => ?_, fun s u x h => ?_⟩
    · change a * f (rational ℚ U q * x) = a * f x
      rw [hf.2.1]
    · change a * f (u * x) = (χ s : ℂ) * (a * f x)
      rw [hf.2.2 s u x h, mul_left_comm]

private theorem intermediate_apply_factor (f : D.ClozelIntermediateContinuousFunctions χ)
    (p : Sₐ × Γ) (u : Uₐ) :
    f.val.val (D.clozelIntermediateProduct (p, u)) = (χ p.1 : ℂ) * f.val.val (i u) := by
  rw [D.product_eq_mul]
  exact f.val.property p (i u)

private theorem scalar_rational_naturality (s : RationalGroupPoints ℚ S₀) :
    scalar (rational ℚ S₀ s) = rational ℚ G (scalarQ s) :=
  (DFunLike.congr_fun (rational_naturality ℚ S₀ S) s).symm

private theorem unitary_rational_naturality (q : RationalGroupPoints ℚ U) :
    unitary (rational ℚ U q) = rational ℚ G (unitaryQ q) :=
  (DFunLike.congr_fun (rational_naturality ℚ U D.rationalUnitaryInclusion) q).symm

private def continuousRestriction :
    D.ClozelIntermediateContinuousFunctions χ →ₗ[ℂ] D.clozelUnitaryCovariantFunctions χ where
  toFun f := ⟨fun x => f.val.val (i x), by
    refine ⟨f.property.comp D.unitaryToIntermediate_continuous, ?_, ?_⟩
    · intro q x
      let principal : Γ := ⟨rational ℚ G (unitaryQ q), ⟨_, rfl⟩⟩
      have h : i (rational ℚ U q) = l (1, principal) := by
        apply Subtype.ext
        change unitary (rational ℚ U q) = scalar 1 * (principal : Gₐ) * unitary 1
        rw [map_one, map_one, one_mul, mul_one, D.unitary_rational_naturality]
      change f.val.val (i (rational ℚ U q * x)) = f.val.val (i x)
      rw [map_mul, h]
      have he := f.val.property (1, principal) (i x)
      change f.val.val (l (1, principal) * i x) = (χ 1 : ℂ) * f.val.val (i x) at he
      simpa only [map_one, Units.val_one, one_mul] using he
    · intro s u x hs
      have h : i u = l (s, 1) := by
        apply Subtype.ext
        change unitary u = scalar s * 1 * unitary 1
        rw [map_one, mul_one, mul_one, hs]
      change f.val.val (i (u * x)) = _
      rw [map_mul, h]
      exact f.val.property (s, 1) (i x)⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

variable (hχ : ∀ a : RationalGroupPoints ℚ S₀, χ (rational ℚ S₀ a) = 1)

include hχ

private theorem value_eq_of_factor_eq (f : D.clozelUnitaryCovariantFunctions χ)
    (p p' : Sₐ × Γ) (u v : Uₐ)
    (h : D.clozelIntermediateProduct (p, u) = D.clozelIntermediateProduct (p', v)) :
    (χ p.1 : ℂ) * f.val u = (χ p'.1 : ℂ) * f.val v := by
  let s := p.1
  let t := p'.1
  let q := (p.2 : Gₐ)
  let r := (p'.2 : Gₐ)
  have he : scalar s * q * unitary u = scalar t * r * unitary v := congrArg Subtype.val h
  have hc : Commute r⁻¹ ((scalar s)⁻¹ * scalar t) :=
    ((D.scalar_commute s r⁻¹).inv_left.mul_left (D.scalar_commute t r⁻¹)).symm
  have hprod : r⁻¹ * q = scalar (s⁻¹ * t) * unitary (v * u⁻¹) := by
    rw [map_mul, map_inv, map_mul, map_inv]
    calc
      r⁻¹ * q = r⁻¹ * ((scalar s)⁻¹ * (scalar s * q * unitary u)) * (unitary u)⁻¹ := by group
      _ = r⁻¹ * ((scalar s)⁻¹ * (scalar t * r * unitary v)) * (unitary u)⁻¹ := by rw [he]
      _ = r⁻¹ * ((scalar s)⁻¹ * scalar t) * (r * unitary v * (unitary u)⁻¹) := by group
      _ = (scalar s)⁻¹ * scalar t * (unitary v * (unitary u)⁻¹) := by rw [hc.eq]; group
  obtain ⟨r₀, hr₀⟩ := p'.2.property
  obtain ⟨q₀, hq₀⟩ := p.2.property
  have hdiag : rational ℚ G (r₀⁻¹ * q₀) = scalar (s⁻¹ * t) * unitary (v * u⁻¹) := by
    rw [map_mul, map_inv, hr₀, hq₀]
    exact hprod
  obtain ⟨a, b, hab⟩ := D.exists_rational_scalar_unitary_of_adelic (r₀⁻¹ * q₀)
    (s⁻¹ * t) (v * u⁻¹) hdiag
  have hab' : scalar (s⁻¹ * t) * unitary (v * u⁻¹) =
      scalar (rational ℚ S₀ a) * unitary (rational ℚ U b) := by
    rw [D.scalar_rational_naturality, D.unitary_rational_naturality, ← map_mul, ← hab, hdiag]
  let c := (s⁻¹ * t)⁻¹ * rational ℚ S₀ a
  let w := v * u⁻¹ * (rational ℚ U b)⁻¹
  have hw : unitary w = scalar c := by
    change unitary ((v * u⁻¹) * (rational ℚ U b)⁻¹) = scalar ((s⁻¹ * t)⁻¹ * rational ℚ S₀ a)
    rw [map_mul unitary, map_inv unitary, map_mul scalar, map_inv scalar]
    rw [show unitary (v * u⁻¹) = (scalar (s⁻¹ * t))⁻¹ *
        (scalar (rational ℚ S₀ a) * unitary (rational ℚ U b)) from
      eq_inv_mul_of_mul_eq hab']
    group
  have hf : f.val v = (χ c : ℂ) * f.val u := by
    have hv : w * (rational ℚ U b * u) = v := by dsimp only [w]; group
    rw [← hv, f.property.2.2 c w _ hw, f.property.2.1]
  have hχc : χ t * χ c = χ s := by
    dsimp only [c]
    rw [map_mul χ, hχ, mul_one, map_inv χ, map_mul χ, map_inv χ]
    group
  change (χ s : ℂ) * f.val u = (χ t : ℂ) * f.val v
  rw [hf, ← mul_assoc, ← Units.val_mul, hχc]

private theorem continuousRestriction_bijective : Function.Bijective (D.continuousRestriction χ) := by
  constructor
  · intro f g he
    apply Subtype.ext
    apply Subtype.ext
    funext y
    obtain ⟨⟨p, u⟩, rfl⟩ := D.clozelIntermediateProduct_surjective y
    rw [D.intermediate_apply_factor, D.intermediate_apply_factor]
    exact congrArg (fun z : D.clozelUnitaryCovariantFunctions χ => (χ p.1 : ℂ) * z.val u) he
  · intro f
    choose z hz using D.clozelIntermediateProduct_surjective
    let F' : J → ℂ := fun y => (χ (z y).1.1 : ℂ) * f.val (z y).2
    have hF (a : (Sₐ × Γ) × Uₐ) :
        F' (D.clozelIntermediateProduct a) = (χ a.1.1 : ℂ) * f.val a.2 :=
      D.value_eq_of_factor_eq χ hχ f (z (D.clozelIntermediateProduct a)).1 a.1
        (z (D.clozelIntermediateProduct a)).2 a.2 (hz _)
    have hcov (p : Sₐ × Γ) (y : J) : F' (l p * y) = σ p (F' y) := by
      have hy : D.clozelIntermediateProduct (p * (z y).1, (z y).2) = l p * y := by
        rw [D.product_eq_mul, map_mul, mul_assoc, ← D.product_eq_mul, hz]
      rw [← hy, hF]
      change (χ (p.1 * (z y).1.1) : ℂ) * f.val (z y).2 =
        (χ p.1 : ℂ) * ((χ (z y).1.1 : ℂ) * f.val (z y).2)
      rw [map_mul, Units.val_mul, mul_assoc]
    have hcont : Continuous F' := by
      apply D.isQuotientMap_clozelIntermediateProduct.continuous_iff.mpr
      exact (((Units.continuous_val.comp χ.continuous).comp
        (continuous_fst.comp continuous_fst)).mul (f.property.1.comp continuous_snd)).congr
        (fun a => (hF a).symm)
    refine ⟨⟨⟨F', hcov⟩, hcont⟩, Subtype.ext (funext fun u => ?_)⟩
    change F' (i u) = f.val u
    have hu : D.clozelIntermediateProduct (1, u) = i u := by rw [D.product_eq_mul, map_one, one_mul]
    rw [← hu, hF]
    simp only [Prod.fst_one, map_one, Units.val_one, one_mul]

/-- Restriction to unitary points identifies the two continuous function spaces. -/
def clozelIntermediateRestrictionEquiv :
    D.ClozelIntermediateContinuousFunctions χ ≃ₗ[ℂ] D.clozelUnitaryCovariantFunctions χ :=
  LinearEquiv.ofBijective (D.continuousRestriction χ) (D.continuousRestriction_bijective χ hχ)

set_option backward.isDefEq.respectTransparency.types false in
/-- The intermediate adelic action on continuous unitary quotient functions. -/
def clozelIntermediateAction : Representation ℂ J (D.clozelUnitaryCovariantFunctions χ) :=
  Langlands.transportRepresentation (V := D.ClozelIntermediateContinuousFunctions χ)
    (W := D.clozelUnitaryCovariantFunctions χ) (D.clozelIntermediateContinuousRightAction χ)
    (D.clozelIntermediateRestrictionEquiv χ hχ)

/-- A factorization of `y g` gives Clozel's formula (5.16) on the unitary space. -/
theorem clozelIntermediateAction_apply_of_mul_eq (g : J) (y u : Uₐ)
    (p : Sₐ × Γ) (h : unitary y * (g : Gₐ) = scalar p.1 * (p.2 : Gₐ) * unitary u)
    (f : D.clozelUnitaryCovariantFunctions χ) :
    (D.clozelIntermediateAction χ hχ g f).val y = (χ p.1 : ℂ) * f.val u := by
  let e := D.clozelIntermediateRestrictionEquiv χ hχ
  change (e.symm f).val.val (i y * g) = _
  have hg : i y * g = D.clozelIntermediateProduct (p, u) := Subtype.ext h
  rw [hg, D.intermediate_apply_factor]
  have he := congrArg (fun z : D.clozelUnitaryCovariantFunctions χ => z.val u) (e.apply_symm_apply f)
  exact congrArg (fun z : ℂ => (χ p.1 : ℂ) * z) he

/-- On unitary adelic elements, the intermediate action is ordinary right translation. -/
theorem clozelIntermediateAction_apply_unitary (y u : Uₐ) (f : D.clozelUnitaryCovariantFunctions χ) :
    (D.clozelIntermediateAction χ hχ (i u) f).val y = f.val (y * u) := by
  have h : unitary y * (i u : Gₐ) = scalar (1 : Sₐ) * 1 * unitary (y * u) := by
    rw [D.clozelUnitaryToIntermediate_val, map_one, mul_one, one_mul, map_mul]
  have he := D.clozelIntermediateAction_apply_of_mul_eq χ hχ (i u) y (y * u) (1, 1) h f
  simpa only [map_one, Units.val_one, one_mul] using he

end Langlands.Shimura.CentralSimpleUnitaryData
