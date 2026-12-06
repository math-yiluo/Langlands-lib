import Langlands.Covering.KazhdanPatterson.KPEisensteinSeriesBasicProperties
import Langlands.Global.AdelicGLBorelWeights
import Langlands.Global.AdelicGLIwasawaWeights
import Langlands.Automorphic.CuspidalL2.SiegelCover

/-! # Spherical majorization of Kazhdan–Patterson inducing sections -/

noncomputable section

set_option autoImplicit false

universe u w

namespace Langlands.KazhdanPatterson

open Filter _root_.Topology Langlands.Covering.GenuineAutomorphic Langlands.GeneralLinear Langlands.Global
open Langlands.Global.PrimitiveAdelicHeight
open Langlands.Global.AdelicBlockDeterminantCharacter (parabolicHalfCharacter)
open NumberField
open NormalizedTwoCocycle.Extension (inl projection)
open scoped NNReal Pointwise

attribute [local instance] trivialCoefficientAction

variable {K : Type u} [Field K] [NumberField K] {n : ℕ} [NeZero n] {r : ℕ}
  {A : Type w} [CommGroup A]
  (D : RestrictedProductCocycleData (adelicTameLinearLevel (kpNumberFieldIntegralRings (K := K))
    (kpNumberFieldTamePlaces (K := K) n) r) A)
  (hA : ∀ a : A, a ^ n = 1)
  {ε : A →* ℂˣ} {f : D.cocycle.Extension → ℂ}

/-- The norm of `f` is bounded by the spherical weight with diagonal exponents `l + ρ`. -/
def HasKPEisensteinSphericalBound (l : Fin r → ℝ) (f : D.cocycle.Extension → ℂ) : Prop :=
  ∃ M : ℝ, 0 < M ∧ ∀ x : D.cocycle.Extension,
    ‖f x‖ ≤ M * iwasawaWeight K r (fun i => l i + borelRho r i)
      (kpNumberFieldAdelicProjection D x)

include hA in
private theorem kpEisensteinSection_norm_eq_of_projection_eq
    (hf : IsGenuine (inl D.cocycle) ε f) {x y : D.cocycle.Extension}
    (hxy : kpNumberFieldAdelicProjection D x = kpNumberFieldAdelicProjection D y) :
    ‖f x‖ = ‖f y‖ := by
  have h : kpNumberFieldAdelicProjection D (x * y⁻¹) = 1 := by
    rw [map_mul, map_inv, hxy, mul_inv_cancel]
  have hz := (kpNumberFieldAdelicProjection_eq_one_iff D _).mp h
  have hx : x = inl D.cocycle (x * y⁻¹).left * y := by
    rw [← hz, inv_mul_cancel_right]
  have hunit (a : A) : ‖(ε a : ℂ)‖ = 1 := by
    apply Complex.norm_eq_one_of_pow_eq_one _ (NeZero.ne n)
    rw [← Units.val_pow_eq_pow_val, ← map_pow, hA, map_one, Units.val_one]
  conv_lhs => rw [hx, hf, norm_mul, hunit, one_mul]

variable [∀ v, TopologicalSpace (D.localCocycle v).Extension]
  [∀ v, IsTopologicalGroup (D.localCocycle v).Extension]
  (hOpen : ∀ᶠ v in cofinite, IsOpen (D.liftedLevel v : Set (D.localCocycle v).Extension))
  (hπ : ∀ v, IsLocalHomeomorph (projection (D.localCocycle v)))
  (c : ℤ)
  (σ : RationalGL K r →* D.cocycle.Extension)
  (hσ : ∀ γ, kpNumberFieldAdelicProjection D (σ γ) = AdelicGL.rational K r γ)
  {ω : kpPowerCenterPreimage D c →* ℂˣ} {l : Fin r → ℝ}

/-- In the Iwasawa decomposition, an inducing section is bounded by the spherical weight
with real exponent `l + ρ`. The constant bounds the norm on a compact set of representatives
after removal of the adelic unipotent, rational diagonal, and diagonal power factors. -/
theorem kpEisensteinSection_exists_norm_le_iwasawaWeight
    (hω : IsKPEisensteinCharacter D c σ ε ω) (hl : IsKPEisensteinExponent D c ω l)
    (hf : f ∈ kpEisensteinSections D c σ hOpen hπ hA hσ ω) :
    HasKPEisensteinSphericalBound D l f := by
  let := D.adelicTopology
  let := D.adelic_isTopologicalGroup hOpen
  let p := kpNumberFieldAdelicProjection D
  let U := kpNumberFieldUnipotentLiftFamily D hOpen hπ σ hA hσ
  obtain ⟨hind, hrat⟩ := Submodule.mem_inf.mp hf
  obtain ⟨hcont, _, _, htor, hunip⟩ := (mem_borelInducedFunctions p U _ _ ω f).mp hind
  have hrat := (mem_rationalTorusInvariantFunctions σ f).mp hrat
  have hgen : IsGenuine (inl D.cocycle) ε f :=
    kpEisensteinSection_isGenuine D σ c hOpen hπ hA hσ hω hf
  have hnorm {x y : D.cocycle.Extension} (h : p x = p y) : ‖f x‖ = ‖f y‖ :=
    kpEisensteinSection_norm_eq_of_projection_eq D hA hgen h
  let H : Subgroup D.cocycle.Extension :=
    { carrier := {u | ∀ e, f (u * e) = f e}
      one_mem' := fun e => by simp
      mul_mem' := fun {x y} hx hy e => by rw [mul_assoc, hx, hy]
      inv_mem' := fun {x} hx e => by simpa [mul_assoc] using (hx (x⁻¹ * e)).symm }
  have hblock {a b : ℕ} (h : a + b = r) (X : Matrix (Fin a) (Fin b) (Adeles K)) :
      blockUnipotent h X ∈ H.map p :=
    ⟨U.lift h (Multiplicative.ofAdd X), hunip h (Multiplicative.ofAdd X),
      U.isUnipotentLift h X⟩
  have hsurj := kpNumberFieldAdelicProjection_surjective D
  have hp := kpNumberFieldAdelicProjection_isLocalHomeomorph D hOpen hπ
  let N (g : AdelicGL K r) : ℝ := ‖f ((hsurj g).choose)‖
  have hN (e : D.cocycle.Extension) : N (p e) = ‖f e‖ :=
    hnorm (hsurj (p e)).choose_spec
  have hNc : Continuous N := by
    apply (hp.isOpenMap.isQuotientMap hp.continuous hsurj).continuous_iff.mpr
    have heq : N ∘ p = fun e => ‖f e‖ := funext hN
    rw [heq]
    exact hcont.norm
  obtain ⟨C, hC, hcover⟩ := exists_isCompact_idele_power_remainders K n
  let G₀ : Set (AdelicGL K r) := (fun q : Fin r → Ideles K => (borelDiagonal K r q).val) ''
    Set.univ.pi (fun _ => C) * (standardCompact K r : Set (AdelicGL K r))
  have hG₀ : IsCompact G₀ := by
    have hdiag : (fun q : Fin r → Ideles K => (borelDiagonal K r q).val) =
        fun q => (diagonalGL q : AdelicGL K r) := by
      funext q
      exact Units.ext rfl
    dsimp only [G₀]
    rw [hdiag]
    exact ((isCompact_univ_pi fun _ => hC).image (continuous_diagonalGL K r)).mul
      (isCompact_standardCompact K r)
  obtain ⟨M, hM⟩ := (hG₀.image hNc).bddAbove
  refine ⟨max 1 M, by positivity, fun x => ?_⟩
  obtain ⟨b, k, hx, hb, hk⟩ := exists_isStandardIwasawaFactorization K r (p x)
  let b₀ : upperTriangularSubgroup r (Adeles K) := ⟨b, hb⟩
  let t (i : Fin r) : Ideles K := upperTriangularDiagonal K r b₀ i
  have hunitri : b * (borelDiagonal K r t).val⁻¹ ∈ upperUnipotent r (Adeles K) := by
    change (b * (borelDiagonal K r t).val⁻¹).val.IsUpperTriangular ∧
      ∀ i, (b * (borelDiagonal K r t).val⁻¹).val i i = 1
    change IsUnitriangular ((b * (GroupScheme.GeneralLinear.diagonalMatrixUnits (Adeles K) t)⁻¹).val)
    rw [← map_inv, Units.val_mul, GroupScheme.GeneralLinear.diagonalMatrixUnits_val]
    exact isUnitriangular_mul_diagonal hb t (fun _ => rfl)
  obtain ⟨v, hv, hvp⟩ := upperUnipotent_mem_of_blockUnipotent (H.map p) hblock
    ⟨_, hunitri⟩
  change p v = b * (borelDiagonal K r t).val⁻¹ at hvp
  choose a s q hq hts hnorms using fun i => hcover (t i)
  let dm := GroupScheme.GeneralLinear.diagonalMatrixUnits (n := Fin r) (Adeles K)
  let dRat := GroupScheme.GeneralLinear.diagonalMatrixUnits K a
  have hprat : p (σ dRat) = dm (fun i => diagonalUnits K (a i)) := by
    rw [hσ]
    apply Units.ext
    ext i j
    simp only [AdelicGL.rational_apply, dRat, dm, GroupScheme.GeneralLinear.diagonalMatrixUnits_val,
      Matrix.diagonal_apply]
    split_ifs with hij
    · rfl
    · exact map_zero _
  obtain ⟨m, hm⟩ := hsurj (dm (s ^ n))
  change p m = dm (s ^ n) at hm
  let m₀ : kpPowerCenterPreimage D c := ⟨m, by
    change p m ∈ kpPowerCenterImage K r n c
    refine ⟨s ^ n, ?_, hm.symm⟩
    exact pi_mem_scalarPiSubgroup fun i => ⟨s i, rfl⟩⟩
  obtain ⟨y, hy⟩ := hsurj (dm q * k)
  change p y = dm q * k at hy
  have hxy : p (v * (σ dRat * (m * y))) = p x := by
    have ht : t = ((fun i => diagonalUnits K (a i)) * s ^ n) * q := funext hts
    have hdm : (borelDiagonal K r t).val =
        (dm (fun i => diagonalUnits K (a i)) * dm (s ^ n)) * dm q := by
      change dm t = _
      rw [ht, map_mul, map_mul]
    rw [hx, map_mul, map_mul, map_mul, hvp, hprat, hm, hy, hdm]
    group
  have hmod : ‖(borelHalfModulus p ⟨m₀, kpPowerCenterPreimage_le_borelPreimage D c m₀.2⟩ : ℂ)‖ =
      ∏ i, ((IdeleAbsoluteValue.full K ((s ^ n) i) : ℝ≥0) : ℝ) ^ borelRho r i := by
    let mB : borelPreimage p := ⟨m₀, kpPowerCenterPreimage_le_borelPreimage D c m₀.2⟩
    have hcast : p.subgroupComap _ mB =
        ⟨(borelDiagonal K r (s ^ n)).val, (BlockShape.singletons_mem_parabolic_iff _ _).mpr
          (borelDiagonal K r (s ^ n)).2⟩ := Subtype.ext hm
    change ‖(parabolicHalfCharacter K (BlockShape.singletons r) (p.subgroupComap _ mB) : ℂ)‖ = _
    rw [hcast]
    exact norm_parabolicHalfCharacter_borelDiagonal K r (s ^ n)
  have hweight : ‖(ω m₀ : ℂ)‖ *
      ‖(borelHalfModulus p ⟨m₀, kpPowerCenterPreimage_le_borelPreimage D c m₀.2⟩ : ℂ)‖ =
      iwasawaWeight K r (fun i => l i + borelRho r i) (p x) := by
    rw [hl m₀ (s ^ n) hm, hmod, hx, iwasawaWeight_borel_mul_compact K r _ b₀ ⟨k, hk⟩]
    rw [← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro i _
    change (((IdeleAbsoluteValue.full K (s i ^ n) : ℝ≥0) : ℝ) ^ l i) *
      (((IdeleAbsoluteValue.full K (s i ^ n) : ℝ≥0) : ℝ) ^ borelRho r i) = _
    rw [hnorms i, ← Real.rpow_add (NNReal.coe_pos.mpr
      (pos_iff_ne_zero.mpr (IdeleAbsoluteValue.full K (t i)).ne_zero)) (l i) (borelRho r i)]
    rfl
  have hyM : ‖f y‖ ≤ max 1 M := by
    rw [← hN y, hy]
    apply le_trans (hM _) (le_max_right _ _)
    refine ⟨dm q * k, Set.mul_mem_mul ⟨q, ?_, rfl⟩ hk, rfl⟩
    exact fun i _ => hq i
  calc
    ‖f x‖ = ‖f (m * y)‖ := by rw [← hnorm hxy, hv, hrat a]
    _ = iwasawaWeight K r (fun i => l i + borelRho r i) (p x) * ‖f y‖ := by
      change ‖f ((m₀ : D.cocycle.Extension) * y)‖ = _
      rw [htor, norm_mul, norm_mul, hweight]
    _ ≤ _ := by
      rw [mul_comm (max 1 M)]
      exact mul_le_mul_of_nonneg_left hyM (iwasawaWeight_pos K r _ _).le

end Langlands.KazhdanPatterson
