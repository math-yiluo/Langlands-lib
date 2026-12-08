import Langlands.Covering.KazhdanPatterson.KPEisensteinSectionMajorant
import Langlands.Covering.KazhdanPatterson.KPThetaWhittakerStatement
import Langlands.Covering.KazhdanPatterson.KPEisensteinBorelInvarianceProof
import Langlands.Covering.GenuineBorelIntertwiningTorusLaw
import Langlands.Global.SUnitIdelePowerRemainders
import Langlands.Global.IwasawaWeightPlaceFactorization

/-! # Spherical majorization of the sections of `𝓕_*(ω')` at `S`-integral points

See `KPStarSectionIntegralMajorant.md`.
-/

noncomputable section

set_option autoImplicit false

universe u w

namespace Langlands.KazhdanPatterson

open Filter _root_.Topology Langlands.Covering.GenuineAutomorphic Langlands.GeneralLinear Langlands.Global
open Langlands.Global.PrimitiveAdelicHeight
open Langlands.Global.IwasawaWeightPlaceFactorization (IsIntegralOutside)
open NumberField
open NormalizedTwoCocycle.Extension (inl projection)
open scoped NNReal Pointwise

attribute [local instance] trivialCoefficientAction

variable {K : Type u} [Field K] [NumberField K] {n : ℕ} [NeZero n] {m : ℕ}
  {A : Type w} [CommGroup A]
  (D : RestrictedProductCocycleData (adelicTameLinearLevel (kpNumberFieldIntegralRings (K := K))
    (kpNumberFieldTamePlaces (K := K) n) (m + 1)) A)
  (hA : ∀ a : A, a ^ n = 1)
  [∀ v, TopologicalSpace (D.localCocycle v).Extension]
  [∀ v, IsTopologicalGroup (D.localCocycle v).Extension]
  (hOpen : ∀ᶠ v in cofinite, IsOpen (D.liftedLevel v : Set (D.localCocycle v).Extension))
  (hπ : ∀ v, IsLocalHomeomorph (projection (D.localCocycle v)))
  (c : ℤ)
  (σ : RationalGL K (m + 1) →* D.cocycle.Extension)
  (hσ : ∀ γ, kpNumberFieldAdelicProjection D (σ γ) = AdelicGL.rational K (m + 1) γ)

/-- A section of `𝓕_*(ω')` is bounded, on the points whose projection is integral at the finite
places outside a finite set `S`, by a constant times the spherical weight with exponent `l + ρ`,
`l` the real exponent of `ω`. -/
theorem kpStarSection_exists_norm_le_iwasawaWeight
    {H : Subgroup D.cocycle.Extension} (hc : kpPowerCenterPreimage D c ≤ H)
    (hB : H ≤ borelPreimage (kpNumberFieldAdelicProjection D))
    {ω : kpPowerCenterPreimage D c →* ℂˣ} {ω' : H →* ℂˣ} {l : Fin (m + 1) → ℝ}
    (hl : IsKPEisensteinExponent D c ω l) (hω' : IsKPStarCharacter D c σ H hc ω ω')
    {f : D.cocycle.Extension → ℂ}
    (hf : f ∈ (letI := D.adelicTopology;
      borelInducedFunctions (kpNumberFieldAdelicProjection D)
        (kpNumberFieldUnipotentLiftFamily D hOpen hπ σ hA hσ) H hB ω'))
    (S : Finset (Global.FinitePlace K)) :
    ∃ M : ℝ, 0 < M ∧ ∀ x : D.cocycle.Extension,
      IsIntegralOutside S (kpNumberFieldAdelicProjection D x) →
        ‖f x‖ ≤ M * iwasawaWeight K (m + 1) (fun i => l i + borelRho (m + 1) i)
          (kpNumberFieldAdelicProjection D x) := by
  let := D.adelicTopology
  let := D.adelic_isTopologicalGroup hOpen
  let p := kpNumberFieldAdelicProjection D
  let U := kpNumberFieldUnipotentLiftFamily D hOpen hπ σ hA hσ
  obtain ⟨hcont, _, _, htor, hunip⟩ := (mem_borelInducedFunctions p U _ _ ω' f).mp hf
  let dm := GroupScheme.GeneralLinear.diagonalMatrixUnits (n := Fin (m + 1)) (Adeles K)
  -- The coefficients act by characters of absolute value one.
  have hnorm_inl (a : A) (e : D.cocycle.Extension) : ‖f (inl D.cocycle a * e)‖ = ‖f e‖ := by
    have ha := inl_mem_kpPowerCenterPreimage D c a
    have hpa : p (inl D.cocycle a) = dm 1 := by
      rw [map_one]
      exact kpNumberFieldAdelicProjection_inl D a
    have h1 : f (inl D.cocycle a * e) = (ω' ⟨_, hc ha⟩ : ℂ) *
        (borelHalfModulus p ⟨inl D.cocycle a, hB (hc ha)⟩ : ℂ) * f e := htor ⟨_, hc ha⟩ e
    have h2 : ω' ⟨inl D.cocycle a, hc ha⟩ = ω ⟨_, ha⟩ := hω'.2.1 ⟨_, ha⟩
    have hω : ‖(ω ⟨_, ha⟩ : ℂ)‖ = _ := hl ⟨_, ha⟩ 1 hpa
    rw [h1, norm_mul, norm_mul, h2, hω, borelHalfModulus_of_map_eq_diagonal (hB (hc ha)) hpa]
    simp
  have hnorm {x y : D.cocycle.Extension} (h : p x = p y) : ‖f x‖ = ‖f y‖ := by
    have h' : p (x * y⁻¹) = 1 := by rw [map_mul, map_inv, h, mul_inv_cancel]
    have hz := (kpNumberFieldAdelicProjection_eq_one_iff D _).mp h'
    have hx : x = inl D.cocycle (x * y⁻¹).left * y := by
      rw [← hz, inv_mul_cancel_right]
    rw [hx, hnorm_inl]
  let Hu : Subgroup D.cocycle.Extension :=
    { carrier := {u | ∀ e, f (u * e) = f e}
      one_mem' := fun e => by simp
      mul_mem' := fun {x y} hx hy e => by rw [mul_assoc, hx, hy]
      inv_mem' := fun {x} hx e => by simpa [mul_assoc] using (hx (x⁻¹ * e)).symm }
  have hblock {a b : ℕ} (h : a + b = m + 1) (X : Matrix (Fin a) (Fin b) (Adeles K)) :
      blockUnipotent h X ∈ Hu.map p :=
    ⟨U.lift h (Multiplicative.ofAdd X), hunip h (Multiplicative.ofAdd X),
      U.isUnipotentLift h X⟩
  have hsurj := kpNumberFieldAdelicProjection_surjective D
  have hp := kpNumberFieldAdelicProjection_isLocalHomeomorph D hOpen hπ
  let N (g : AdelicGL K (m + 1)) : ℝ := ‖f ((hsurj g).choose)‖
  have hN (e : D.cocycle.Extension) : N (p e) = ‖f e‖ :=
    hnorm (hsurj (p e)).choose_spec
  have hNc : Continuous N := by
    apply (hp.isOpenMap.isQuotientMap hp.continuous hsurj).continuous_iff.mpr
    have heq : N ∘ p = fun e => ‖f e‖ := funext hN
    rw [heq]
    exact hcont.norm
  obtain ⟨C, hC, hcover⟩ :=
    SUnitIdelePowerRemainders.exists_isCompact_sUnit_power_remainders K S
      (Nat.pos_of_ne_zero (NeZero.ne n))
  let G₀ : Set (AdelicGL K (m + 1)) :=
    (fun q : Fin (m + 1) → Ideles K => (borelDiagonal K (m + 1) q).val) ''
      Set.univ.pi (fun _ => C) * (standardCompact K (m + 1) : Set (AdelicGL K (m + 1)))
  have hG₀ : IsCompact G₀ := by
    have hdiag : (fun q : Fin (m + 1) → Ideles K => (borelDiagonal K (m + 1) q).val) =
        fun q => (diagonalGL q : AdelicGL K (m + 1)) := by
      funext q
      exact Units.ext rfl
    dsimp only [G₀]
    rw [hdiag]
    exact ((isCompact_univ_pi fun _ => hC).image (continuous_diagonalGL K (m + 1))).mul
      (isCompact_standardCompact K (m + 1))
  obtain ⟨M, hM⟩ := (hG₀.image hNc).bddAbove
  let e : Fin (m + 1) → ℝ := fun i => l i + borelRho (m + 1) i
  let φ : (Fin (m + 1) → Ideles K) → ℝ := fun q =>
    ∏ i, ((IdeleAbsoluteValue.full K (q i) : ℝ≥0) : ℝ) ^ (-e i)
  have hφ : Continuous φ := by
    refine continuous_finsetProd _ fun i _ => ?_
    refine Continuous.rpow_const ?_ fun q => Or.inl (IdeleAbsoluteValue.full_pos K _).ne'
    exact NNReal.continuous_coe.comp (Units.continuous_val.comp
      ((IdeleAbsoluteValue.full K).continuous.comp (continuous_apply i)))
  obtain ⟨M₁, hM₁⟩ := ((isCompact_univ_pi fun _ => hC).image hφ).bddAbove
  refine ⟨max 1 M * max 1 M₁, by positivity, fun x hx => ?_⟩
  obtain ⟨b, k, hxbk, hb, hk⟩ := exists_isStandardIwasawaFactorization K (m + 1) (p x)
  let b₀ : upperTriangularSubgroup (m + 1) (Adeles K) := ⟨b, hb⟩
  let t (i : Fin (m + 1)) : Ideles K := upperTriangularDiagonal K (m + 1) b₀ i
  have ht₁ (i : Fin (m + 1)) (v : Global.FinitePlace K) (hv : v ∉ S) :
      ‖(finiteIdeleProjection K v (t i) : FiniteCompletion K v)‖ = 1 :=
    IwasawaWeightPlaceFactorization.norm_diag_eq_one hxbk hb hk (hx v hv) i
  have hunitri : b * (borelDiagonal K (m + 1) t).val⁻¹ ∈ upperUnipotent (m + 1) (Adeles K) := by
    change (b * (borelDiagonal K (m + 1) t).val⁻¹).val.IsUpperTriangular ∧
      ∀ i, (b * (borelDiagonal K (m + 1) t).val⁻¹).val i i = 1
    change IsUnitriangular ((b * (GroupScheme.GeneralLinear.diagonalMatrixUnits (Adeles K) t)⁻¹).val)
    rw [← map_inv, Units.val_mul, GroupScheme.GeneralLinear.diagonalMatrixUnits_val]
    exact isUnitriangular_mul_diagonal hb t (fun _ => rfl)
  obtain ⟨v, hv, hvp⟩ := upperUnipotent_mem_of_blockUnipotent (Hu.map p) hblock
    ⟨_, hunitri⟩
  change p v = b * (borelDiagonal K (m + 1) t).val⁻¹ at hvp
  choose s q hq hts using fun i => hcover (t i) (ht₁ i)
  obtain ⟨mm, hm⟩ := hsurj (dm (s ^ n))
  change p mm = dm (s ^ n) at hm
  let m₀ : kpPowerCenterPreimage D c := ⟨mm, by
    change p mm ∈ kpPowerCenterImage K (m + 1) n c
    refine ⟨s ^ n, ?_, hm.symm⟩
    exact pi_mem_scalarPiSubgroup fun i => ⟨s i, rfl⟩⟩
  let y := (v * mm)⁻¹ * x
  have hxy : x = v * (mm * y) := by simp only [y]; group
  have htq : t = s ^ n * q := funext hts
  have hy : p y = dm q * k := by
    have hdm : (borelDiagonal K (m + 1) t).val = dm (s ^ n) * dm q := by
      change dm t = _
      rw [htq, map_mul]
    simp only [y, map_mul, map_inv, hvp, hm, hxbk, hdm]
    group
  have hyM : ‖f y‖ ≤ max 1 M := by
    rw [← hN y, hy]
    apply le_trans (hM _) (le_max_right _ _)
    refine ⟨dm q * k, Set.mul_mem_mul ⟨q, ?_, rfl⟩ hk, rfl⟩
    exact fun i _ => hq i
  have hqM : φ q ≤ max 1 M₁ :=
    le_trans (hM₁ ⟨q, fun i _ => hq i, rfl⟩) (le_max_right _ _)
  -- The norm of the section at `x`.
  have hfm : f (mm * y) = (ω m₀ : ℂ) *
      (borelHalfModulus p ⟨mm, hB (hc m₀.2)⟩ : ℂ) * f y := by
    have h1 : f (mm * y) = (ω' ⟨mm, hc m₀.2⟩ : ℂ) *
        (borelHalfModulus p ⟨mm, hB (hc m₀.2)⟩ : ℂ) * f y := htor ⟨mm, hc m₀.2⟩ y
    rw [h1, hω'.2.1 m₀]
  let a (i : Fin (m + 1)) : ℝ := ((IdeleAbsoluteValue.full K ((s ^ n) i) : ℝ≥0) : ℝ)
  have ha₀ (i : Fin (m + 1)) : 0 < a i := IdeleAbsoluteValue.full_pos K _
  have hfx : ‖f x‖ = (∏ i, a i ^ e i) * ‖f y‖ := by
    rw [hxy, hv (mm * y), hfm, norm_mul, norm_mul, hl m₀ (s ^ n) hm,
      borelHalfModulus_of_map_eq_diagonal (hB (hc m₀.2)) hm, Complex.norm_real,
      Real.norm_of_nonneg (Finset.prod_nonneg fun i _ => (Real.rpow_pos_of_pos (ha₀ i) _).le),
      ← Finset.prod_mul_distrib]
    congr 1
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [← Real.rpow_add (ha₀ i)]
  have hweight : iwasawaWeight K (m + 1) e (p x) = ∏ i,
      ((IdeleAbsoluteValue.full K (t i) : ℝ≥0) : ℝ) ^ e i := by
    rw [hxbk]
    exact iwasawaWeight_borel_mul_compact K (m + 1) e b₀ ⟨k, hk⟩
  have hsplit : (∏ i, a i ^ e i) = iwasawaWeight K (m + 1) e (p x) * φ q := by
    rw [hweight, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ => ?_
    have hti : ((IdeleAbsoluteValue.full K (t i) : ℝ≥0) : ℝ) =
        a i * ((IdeleAbsoluteValue.full K (q i) : ℝ≥0) : ℝ) := by
      rw [hts i, map_mul]
      rfl
    have hq₀ : 0 < ((IdeleAbsoluteValue.full K (q i) : ℝ≥0) : ℝ) :=
      IdeleAbsoluteValue.full_pos K _
    rw [hti, Real.mul_rpow (ha₀ i).le hq₀.le, Real.rpow_neg hq₀.le, mul_assoc,
      mul_inv_cancel₀ (Real.rpow_pos_of_pos hq₀ _).ne', mul_one]
  have hW := (iwasawaWeight_pos K (m + 1) e (p x)).le
  have hφ₀ : 0 ≤ φ q :=
    Finset.prod_nonneg fun i _ => (Real.rpow_pos_of_pos (IdeleAbsoluteValue.full_pos K _) _).le
  calc ‖f x‖ = iwasawaWeight K (m + 1) e (p x) * φ q * ‖f y‖ := by rw [hfx, hsplit]
    _ ≤ iwasawaWeight K (m + 1) e (p x) * max 1 M₁ * max 1 M := by
      gcongr
    _ = max 1 M * max 1 M₁ * iwasawaWeight K (m + 1) e (p x) := by ring

end Langlands.KazhdanPatterson
