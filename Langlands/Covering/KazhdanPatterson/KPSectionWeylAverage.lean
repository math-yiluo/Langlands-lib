import Langlands.Covering.KazhdanPatterson.KPSectionIntertwiningFubini
import Langlands.Covering.KazhdanPatterson.KPSectionWeylConjugation

/-! # The Weyl intertwining integral and the conjugate section average -/

noncomputable section

set_option autoImplicit false

namespace Langlands.KazhdanPatterson

open Langlands.Covering.GenuineAutomorphic Langlands.GeneralLinear Langlands.Global NumberField
open _root_.MeasureTheory

attribute [local instance] trivialCoefficientAction

universe u v

section KPRationalPowerCenter

variable {K : Type u} [Field K] [NumberField K] {n : ℕ} [NeZero n] {r : ℕ}
  {A : Type v} [CommGroup A]
  (D : RestrictedProductCocycleData (adelicTameLinearLevel (kpNumberFieldIntegralRings (K := K))
    (kpNumberFieldTamePlaces (K := K) n) r) A) (c : ℤ)
  (σ : RationalGL K r →* D.cocycle.Extension)
  (hσ : ∀ γ, kpNumberFieldAdelicProjection D (σ γ) = AdelicGL.rational K r γ)

local notation "S₀" => kpRationalPowerCenterSubgroup D c σ
local notation "p" => kpNumberFieldAdelicProjection D

include hσ in
private theorem inv_mul_mem_kpRationalPowerCenterSubgroup_weyl (w : Equiv.Perm (Fin r))
    {z : D.cocycle.Extension} (hz : z ∈ S₀) :
    (σ (GroupScheme.GeneralLinear.permGL K w))⁻¹ * z *
      σ (GroupScheme.GeneralLinear.permGL K w) ∈ S₀ := by
  let a := σ (GroupScheme.GeneralLinear.permGL K w)
  let e := (MulAut.conj a⁻¹).toMonoidHom
  have hle : Subgroup.map e S₀ ≤ S₀ := by
    rw [kpRationalPowerCenterSubgroup, Subgroup.map_sup, sup_le_iff]
    constructor
    · rintro _ ⟨_, ⟨t, rfl⟩, rfl⟩
      apply Subgroup.mem_sup_left
      refine ⟨t ∘ w, ?_⟩
      change σ (GroupScheme.GeneralLinear.diagonalMatrixUnits K (t ∘ w)) =
        a⁻¹ * σ (GroupScheme.GeneralLinear.diagonalMatrixUnits K t) * (a⁻¹)⁻¹
      rw [inv_inv]
      dsimp only [a]
      rw [← map_inv, ← map_mul, ← map_mul, permGL_inv_mul_diagonalMatrixUnits_mul]
    · rintro _ ⟨m, hm, rfl⟩
      apply Subgroup.mem_sup_right
      obtain ⟨t, ⟨δ, hδ, ht⟩, hpm⟩ := hm
      refine ⟨t ∘ w, ⟨δ, hδ, fun i => ht (w i)⟩, ?_⟩
      have hpa : p a = GroupScheme.GeneralLinear.permGL (Adeles K) w := by
        dsimp only [a]
        rw [hσ, permGL_eq_permutation, CuspidalPairEisenstein.rational_permutation,
          permGL_eq_permutation]
      change GroupScheme.GeneralLinear.diagonalMatrixUnits (Adeles K) (t ∘ w) =
        p (a⁻¹ * m * (a⁻¹)⁻¹)
      rw [inv_inv, map_mul, map_mul, map_inv, hpa, ← hpm,
        permGL_inv_mul_diagonalMatrixUnits_mul]
  simpa only [e, MulEquiv.coe_toMonoidHom, MulAut.conj_apply, inv_inv] using
    hle (Subgroup.mem_map_of_mem e hz)

include hσ in
/-- Rational Weyl lifts preserve the product of the rational diagonal torus and the
adelic power-center subgroup. -/
theorem conj_mem_kpRationalPowerCenterSubgroup_weyl_iff (w : Equiv.Perm (Fin r))
    (z : D.cocycle.Extension) :
    MulAut.conj (σ (GroupScheme.GeneralLinear.permGL K w)) z ∈ S₀ ↔ z ∈ S₀ := by
  let a := σ (GroupScheme.GeneralLinear.permGL K w)
  have hinv : σ (GroupScheme.GeneralLinear.permGL K w⁻¹) = a⁻¹ := by
    simp only [a, ← map_inv, permGL_eq_permutation]
  constructor
  · intro hz
    simpa only [MulAut.conj_apply, inv_mul_cancel_left, mul_assoc, inv_mul_cancel,
      mul_one] using inv_mul_mem_kpRationalPowerCenterSubgroup_weyl D c σ hσ w hz
  · intro hz
    simpa only [hinv, inv_inv, MulAut.conj_apply] using
      inv_mul_mem_kpRationalPowerCenterSubgroup_weyl D c σ hσ w⁻¹ hz

variable [TopologicalSpace D.cocycle.Extension] [IsTopologicalGroup D.cocycle.Extension]
  (w : Equiv.Perm (Fin r)) (H : Subgroup D.cocycle.Extension)

local notation "a" => σ (GroupScheme.GeneralLinear.permGL K w)
local notation "H'" => H.map ((MulAut.conj a) : D.cocycle.Extension →* D.cocycle.Extension)
local notation "e" => (MulEquiv.subgroupMap (MulAut.conj a) H : H ≃* H')
local notation "Q" => H ⧸ Subgroup.subgroupOf S₀ H
local notation "Q'" => H' ⧸ Subgroup.subgroupOf S₀ H'

/-- The quotient homeomorphism induced by a rational Weyl lift on the torus average. -/
def kpSectionWeylQuotient : Q ≃ₜ Q' :=
  kpSectionConjugateQuotient H S₀ a (conj_mem_kpRationalPowerCenterSubgroup_weyl_iff D c σ hσ w)

local instance weylAverageQuotientMeasurableSpace : MeasurableSpace Q := borel Q
local instance weylAverageQuotientBorelSpace : BorelSpace Q := ⟨rfl⟩
local instance weylAverageTargetMeasurableSpace : MeasurableSpace Q' := borel Q'
local instance weylAverageTargetBorelSpace : BorelSpace Q' := ⟨rfl⟩
local instance weylAverageAdeleMeasurableSpace : MeasurableSpace (Adeles K) := borel _

set_option maxHeartbeats 1200000 in
/-- For the pulled-back averaging measure, Fubini and the Weyl change of variables
identify the intertwining integral of the section average with the conjugate average
of the intertwining integral. -/
theorem borelIntertwiningIntegral_kpSectionAverage_weyl
    (U : UnipotentLiftFamily p σ) (hcent : (p).ker ≤ Subgroup.center D.cocycle.Extension)
    (hpow : ∀ z ∈ (p).ker, z ^ n = 1)
    (L : upperUnipotent r (Adeles K) →* D.cocycle.Extension) (hL : IsCompatibleBorelLift U L)
    (ν : Measure (Adeles K)) [SigmaFinite ν] [ν.IsAddHaarMeasure]
    (hH : ∀ x ∈ H, ∀ y ∈ H, x * y = y * x)
    (hB : H ≤ borelPreimage p) (hT' : H' ≤ kpAdelicTorusPreimage D)
    (χ : H →* ℂˣ) (χ' : H' →* ℂˣ) (hχ : ∀ h : H, χ' (e h) = χ h)
    (μ' : Measure Q') [IsFiniteMeasure μ'] (f : D.cocycle.Extension → ℂ)
    (hf : ∀ h : H, (h : D.cocycle.Extension) ∈ S₀ →
      ∀ z, f (h * z) = kpSectionFactor p H hB χ h * f z)
    (g : D.cocycle.Extension)
    (hint : Integrable (kpSectionIntertwiningIntegrand U w (S := S₀) hB χ f g)
      ((μ'.map (kpSectionWeylQuotient D c σ hσ w H).symm).prod (Measure.pi fun _ => ν))) :
    borelIntertwiningIntegral U ν w
      (kpSectionAverage p H S₀ hB χ (μ'.map (kpSectionWeylQuotient D c σ hσ w H).symm) f) g =
    kpSectionAverage p H' S₀ (hT'.trans (kpAdelicTorusPreimage_le_borelPreimage D)) χ' μ'
      (borelIntertwiningIntegral U ν w f) g := by
  let d := kpSectionWeylQuotient D c σ hσ w H
  let hB' := hT'.trans (kpAdelicTorusPreimage_le_borelPreimage D)
  let I := borelIntertwiningIntegral U ν w
  have hH' : ∀ x ∈ H', ∀ y ∈ H', x * y = y * x := by
    rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
    rw [← map_mul, ← map_mul, hH x hx y hy]
  have hco (h : H) : a⁻¹ * ((e h : H') : D.cocycle.Extension) * a = h := by
    change a⁻¹ * (a * (h : D.cocycle.Extension) * a⁻¹) * a = h
    group
  have hchange (h : H) (z : D.cocycle.Extension) :
      I (fun y => (kpSectionFactor p H hB χ h)⁻¹ * f (h * y)) z =
        (kpSectionFactor p H' hB' χ' (e h))⁻¹ * I f ((e h : H') * z) :=
    borelIntertwiningIntegral_comp_mul_left_sectionFactor_inv U (NeZero.pos n) hcent hpow
      L hL ν w f hT' h (e h) (hco h) (hχ h) z
  have hf' (h' : H') (hs' : (h' : D.cocycle.Extension) ∈ S₀) (z : D.cocycle.Extension) :
      I f (h' * z) = kpSectionFactor p H' hB' χ' h' * I f z := by
    obtain ⟨h, rfl⟩ := (e).surjective h'
    have hs : (h : D.cocycle.Extension) ∈ S₀ :=
      (conj_mem_kpRationalPowerCenterSubgroup_weyl_iff D c σ hσ w h).mp hs'
    have hl : (fun y => (kpSectionFactor p H hB χ h)⁻¹ * f (h * y)) = f := by
      funext y
      rw [hf h hs y, ← mul_assoc, inv_mul_cancel₀ (kpSectionFactor_ne_zero p H hB χ h), one_mul]
    have hc := hchange h z
    rw [hl] at hc
    rw [hc, ← mul_assoc, mul_inv_cancel₀ (kpSectionFactor_ne_zero p H' hB' χ' (e h)), one_mul]
  have hq (q : Q) :
      I (fun y => kpSectionAverageIntegrand p H S₀ hB χ f y q) g =
        kpSectionAverageIntegrand p H' S₀ hB' χ' (I f) g (d q) := by
    refine QuotientGroup.induction_on q ?_
    intro h
    have hd : d (h : Q) = QuotientGroup.mk (s := Subgroup.subgroupOf S₀ H') (e h) :=
      kpSectionConjugateQuotient_mk H S₀ a
        (conj_mem_kpRationalPowerCenterSubgroup_weyl_iff D c σ hσ w) h
    rw [hd, kpSectionAverageIntegrand_mk hH' hf' (e h) g]
    simp_rw [kpSectionAverageIntegrand_mk hH hf h]
    exact hchange h g
  rw [borelIntertwiningIntegral_kpSectionAverage_eq_integral U w _ ν g hint]
  let F (q : Q) := I (fun y => kpSectionAverageIntegrand p H S₀ hB χ f y q) g
  change ∫ q, F q ∂(μ'.map d.symm) =
    ∫ q, kpSectionAverageIntegrand p H' S₀ hB' χ' (I f) g q ∂μ'
  calc
    _ = ∫ q, F (d.symm q) ∂μ' := integral_map_equiv (μ := μ') d.symm.toMeasurableEquiv F
    _ = _ := integral_congr_ae (ae_of_all _ fun q => by
      simpa only [Homeomorph.apply_symm_apply] using hq (d.symm q))

end KPRationalPowerCenter

end Langlands.KazhdanPatterson
