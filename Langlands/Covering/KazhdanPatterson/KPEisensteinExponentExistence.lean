import Langlands.Automorphic.RankOneDeterminantBand
import Langlands.Covering.KazhdanPatterson.KPAdelicTorusInduction
import Langlands.Covering.KazhdanPatterson.KPCoverBorelData
import Langlands.Covering.KazhdanPatterson.KPExceptionalRootCharacters
import Langlands.Global.IdeleNormAbsoluteValue

/-! # Real exponents of adelic power-center characters -/

noncomputable section

universe u w

open Filter Langlands.Global Langlands.GeneralLinear NumberField
open scoped NNReal

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1300000

namespace Langlands.KazhdanPatterson

open NormalizedTwoCocycle.Extension (projection)

attribute [local instance] trivialCoefficientAction

private theorem exists_exponent_of_positiveIdeleCharacter
    {K : Type u} [Field K] [NumberField K]
    (χ : Ideles K →ₜ* ℝ≥0ˣ) (hχ : ∀ a : Kˣ, χ (diagonalUnits K a) = 1) :
    ∃ b : ℝ, ∀ x : Ideles K,
      ((χ x : ℝ≥0) : ℝ) = ((IdeleAbsoluteValue.full K x : ℝ≥0) : ℝ) ^ b := by
  let e (x : ℝ) : ℝ≥0ˣ := Units.mk0 ⟨Real.exp x, (Real.exp_pos x).le⟩
    (fun h => (Real.exp_pos x).ne' (congrArg (fun z : ℝ≥0 => (z : ℝ)) h))
  have he : Continuous e :=
    Units.isEmbedding_val₀.continuous_iff.mpr (Real.continuous_exp.subtype_mk _)
  have headd (x y : ℝ) : e (x + y) = e x * e y :=
    Units.ext (NNReal.eq (Real.exp_add x y))
  let θ := χ.comp (IdeleAbsoluteValue.normSection K)
  let θval (x : ℝ≥0ˣ) : ℝ := ((θ x : ℝ≥0) : ℝ)
  have hpos (x : ℝ≥0ˣ) : 0 < θval x :=
    NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr (θ x).ne_zero)
  let f : ℝ →+ ℝ := AddMonoidHom.mk' (fun t => Real.log (θval (e t))) fun x y => by
    simp only [headd, θval, map_mul, Units.val_mul, NNReal.coe_mul]
    exact Real.log_mul (hpos (e x)).ne' (hpos (e y)).ne'
  have hf : Continuous f := Continuous.log
    (NNReal.continuous_coe.comp (Units.continuous_val.comp (θ.continuous.comp he)))
    (fun x => (hpos (e x)).ne')
  have hlin (t : ℝ) : f t = t * f 1 := by
    simpa only [smul_eq_mul, mul_one] using map_real_smul f hf t 1
  refine ⟨f 1, fun x => ?_⟩
  let a := IdeleAbsoluteValue.full K x
  let s := IdeleAbsoluteValue.normSection K a
  have ha : 0 < ((a : ℝ≥0) : ℝ) := IdeleAbsoluteValue.full_pos K x
  have hsa : e (Real.log ((a : ℝ≥0) : ℝ)) = a :=
    Units.ext (NNReal.eq (Real.exp_log ha))
  have hxs : IdeleAbsoluteValue.full K (x * s⁻¹) = 1 := by
    rw [map_mul, map_inv, IdeleAbsoluteValue.full_normSection, mul_inv_cancel]
  have hxs' := IdeleAbsoluteValue.apply_eq_one_of_full_eq_one K χ hχ _ hxs
  rw [map_mul, map_inv, mul_inv_eq_one] at hxs'
  change ((χ x : ℝ≥0) : ℝ) = ((a : ℝ≥0) : ℝ) ^ f 1
  rw [hxs', Real.rpow_def_of_pos ha]
  have hf' := hlin (Real.log ((a : ℝ≥0) : ℝ))
  change Real.log (θval (e (Real.log ((a : ℝ≥0) : ℝ)))) = _ at hf'
  rw [hsa] at hf'
  rw [← hf', Real.exp_log (hpos a)]
  rfl

variable {K : Type u} [Field K] [NumberField K] {r n : ℕ} [NeZero n] {C : Type w} [CommGroup C]
  (D : RestrictedProductCocycleData (adelicTameLinearLevel (kpNumberFieldIntegralRings (K := K))
    (kpNumberFieldTamePlaces (K := K) n) r) C)
  (c : ℤ) (σ : RationalGL K r →* D.cocycle.Extension)
  [∀ v, TopologicalSpace (D.localCocycle v).Extension]
  [∀ v, IsTopologicalGroup (D.localCocycle v).Extension]

local notation "E" => D.cocycle.Extension
local notation "p" => kpNumberFieldAdelicProjection D
local notation "Z" => kpPowerCenterPreimage D c
local notation "B" => kpPowerCenterImage K r n c
local notation "diag" => GroupScheme.GeneralLinear.diagonalMatrixUnits (Adeles K)

/-- Every continuous rationally trivial inducing character of the adelic power center
has a real exponent, provided the projection is locally homeomorphic and the
covering coefficients have exponent dividing the degree. -/
def KPEisensteinExponentExistenceStatement : Prop :=
  have := ‹∀ v, IsTopologicalGroup (D.localCocycle v).Extension›;
  (∀ a : C, a ^ n = 1) →
  (∀ x, p (σ x) = AdelicGL.rational K r x) →
  (∀ᶠ v in cofinite, IsOpen (D.liftedLevel v : Set (D.localCocycle v).Extension)) →
  (∀ v, IsLocalHomeomorph (projection (D.localCocycle v))) →
  ∀ (ε : C →* ℂˣ) (ω : Z →* ℂˣ),
    IsKPEisensteinCharacter D c σ ε ω → ∃ l : Fin r → ℝ, IsKPEisensteinExponent D c ω l

theorem kpEisensteinExponentExistence : KPEisensteinExponentExistenceStatement D c σ := by
  intro hC hσ hOpen hπ ε ω hω
  let := D.adelicTopology
  let q : Z →* B := ((p).comp (Z).subtype).codRestrict B (fun m => m.property)
  have hq : Function.Surjective q := by
    intro b
    obtain ⟨m, hm⟩ := kpNumberFieldAdelicProjection_surjective D b
    exact ⟨⟨m, show p m ∈ B by rw [hm]; exact b.property⟩, Subtype.ext hm⟩
  have hqc : Continuous q :=
    ((kpNumberFieldAdelicProjection_continuous D hOpen hπ).comp
      continuous_subtype_val).subtype_mk _
  have hqo : IsOpenMap q := by
    change IsOpenMap ((B : Set (AdelicGL K r)).restrictPreimage (p))
    exact (kpNumberFieldAdelicProjection_isOpenMap D hOpen hπ).restrictPreimage (B : Set _)
  let absω : Z →* ℝ≥0ˣ := (Units.map (nnnormHom : ℂ →*₀ ℝ≥0).toMonoidHom).comp ω
  have habsc : Continuous absω :=
    (Continuous.units_map _ continuous_nnnorm).comp hω.1
  have hker : q.ker ≤ absω.ker := by
    intro x hx
    have hxp : p x = 1 := congrArg Subtype.val (MonoidHom.mem_ker.mp hx)
    have hxpow : x ^ n = 1 := Subtype.ext
      (kpNumberFieldAdelicProjection_ker_pow_eq_one D hC x (MonoidHom.mem_ker.mpr hxp))
    have hpow : absω x ^ n = 1 := by rw [← map_pow, hxpow, map_one]
    apply MonoidHom.mem_ker.mpr
    apply Units.ext
    apply NNReal.eq
    apply (pow_left_inj₀ (NNReal.coe_nonneg _) zero_le_one (NeZero.ne n)).mp
    simpa only [Units.val_pow_eq_pow_val, NNReal.coe_pow, Units.val_one, NNReal.coe_one, one_pow]
      using congrArg (fun z : ℝ≥0ˣ => ((z : ℝ≥0) : ℝ)) hpow
  let η : B →* ℝ≥0ˣ := q.liftOfSurjective hq ⟨absω, hker⟩
  have hη (m : Z) : η (q m) = absω m :=
    MonoidHom.liftOfRightInverse_comp_apply _ _ _ _ _
  have hηc : Continuous η := by
    apply (hqo.isQuotientMap hqc hq).continuous_iff.mpr
    change Continuous (fun m : Z => η (q m))
    rw [funext hη]
    exact habsc
  let P : (Fin r → Ideles K) →* B :=
    ((diag).comp (powMonoidHom n)).codRestrict B (diagonalMatrixUnits_pow_mem_kpPowerCenterImage c)
  have hdiag : Continuous (diag : (Fin r → Ideles K) →* AdelicGL K r) := by
    apply Units.continuous_iff.mpr
    constructor
    · change Continuous (fun t : Fin r → Ideles K => Matrix.diagonal fun i => (t i).val)
      exact (continuous_pi fun i => Units.continuous_val.comp (continuous_apply i)).matrix_diagonal
    · change Continuous (fun t : Fin r → Ideles K => Matrix.diagonal fun i => ((t i)⁻¹).val)
      exact (continuous_pi fun i => Units.continuous_coe_inv.comp (continuous_apply i)).matrix_diagonal
  let ξ : (Fin r → Ideles K) →ₜ* ℝ≥0ˣ :=
    ⟨η.comp P, hηc.comp ((hdiag.comp (continuous_id.pow n)).subtype_mk _)⟩
  have hξtriv (t : Fin r → Kˣ) : ξ (fun i => diagonalUnits K (t i)) = 1 := by
    let b := P (fun i => diagonalUnits K (t i))
    let y := σ (GroupScheme.GeneralLinear.diagonalMatrixUnits K (t ^ n))
    have hy : p y = b := by
      change p y = diag ((fun i => diagonalUnits K (t i)) ^ n)
      rw [hσ, adelicGL_rational_diagonalMatrixUnits]
      congr 1
      funext i
      exact map_pow (diagonalUnits K) (t i) n
    let z : Z := ⟨y, show p y ∈ B by rw [hy]; exact b.property⟩
    change η b = 1
    rw [← show q z = b from Subtype.ext hy, hη]
    change Units.map (nnnormHom : ℂ →*₀ ℝ≥0).toMonoidHom (ω z) = 1
    rw [hω.2.2 (t ^ n) z rfl, map_one]
  let χ (i : Fin r) : Ideles K →ₜ* ℝ≥0ˣ :=
    ξ.comp ⟨MonoidHom.mulSingle (fun _ : Fin r => Ideles K) i,
      continuous_mulSingle (A := fun _ : Fin r => Ideles K) i⟩
  have hχ (i : Fin r) (a : Kˣ) : χ i (diagonalUnits K a) = 1 := by
    change ξ (Pi.mulSingle i (diagonalUnits K a)) = 1
    rw [← funext (Pi.apply_mulSingle (fun _ => diagonalUnits K)
      (fun _ => map_one (diagonalUnits K)) i a)]
    exact hξtriv (Pi.mulSingle i a)
  choose b hb using fun i => exists_exponent_of_positiveIdeleCharacter (χ i) (hχ i)
  refine ⟨fun i => b i / n, fun m t hm => ?_⟩
  have hξvalue : ((ξ t : ℝ≥0) : ℝ) = ‖(ω m : ℂ)‖ ^ n := by
    have hqpow : q (m ^ n) = P t := Subtype.ext (by
      change p ((m ^ n : Z) : E) = diag (t ^ n)
      rw [Subgroup.coe_pow, map_pow, hm, map_pow])
    change ((η (P t) : ℝ≥0) : ℝ) = _
    rw [← hqpow, hη, map_pow, Units.val_pow_eq_pow_val, NNReal.coe_pow]
    rfl
  have hdecomp : ξ t = ∏ i, χ i (t i) := by
    change ξ t = ∏ i, ξ (Pi.mulSingle i (t i))
    rw [← map_prod, Finset.univ_prod_mulSingle]
  apply (pow_left_inj₀ (norm_nonneg _) (Finset.prod_nonneg fun i _ =>
    Real.rpow_nonneg (NNReal.coe_nonneg _) _) (NeZero.ne n)).mp
  rw [← hξvalue, hdecomp, Units.coe_prod, NNReal.coe_prod, ← Finset.prod_pow]
  apply Finset.prod_congr rfl
  intro i _
  rw [hb i, ← Real.rpow_mul_natCast (NNReal.coe_nonneg _),
    div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr (NeZero.ne n))]

end Langlands.KazhdanPatterson
