import Langlands.Covering.KazhdanPatterson.KPEisensteinSectionMajorant
import Langlands.Covering.KazhdanPatterson.KPStarSectionSelmerSupport

/-!
# Spherical majorization of the sum over the rational torus of a Borel-induced function

For a function `f` on the number field cover induced from a quasicharacter `ω'` of a subgroup
`Hs ⊇ H̃_{n,𝔸} Z̃_𝔸` of the covered Borel subgroup, the sum `∑_t ‖f(σ(diag t) x)‖` over the rational
torus modulo `kpRationalPowerCenterTorus` (`kpRationalTorusNormSum`) is bounded by a finite
constant times the spherical weight with exponents `l + ρ`, provided only finitely many classes
contribute over each compact set of ideles (`exists_kpRationalTorusNormSum_le_iwasawaWeight`).
This is the domination used for the absolute convergence of `g ↦ ∑_t f(σ(t) g)` in Kazhdan and
Patterson, *Metaplectic forms*, §II.
-/

noncomputable section

set_option autoImplicit false

universe u w

namespace Langlands.KazhdanPatterson

open Filter _root_.Topology Langlands.Covering.GenuineAutomorphic Langlands.GeneralLinear Langlands.Global
open Langlands.Global.PrimitiveAdelicHeight
open Langlands.Global.AdelicBlockDeterminantCharacter (parabolicHalfCharacter)
open NumberField
open NormalizedTwoCocycle.Extension (inl projection)
open scoped NNReal ENNReal Pointwise

attribute [local instance] trivialCoefficientAction

/-- Conjugation by an invertible diagonal matrix preserves the upper unipotent matrices. -/
theorem diagonalMatrixUnits_conj_mem_upperUnipotent {R : Type*} [CommRing R] {r : ℕ}
    (t : Fin r → Rˣ) {g : GeneralLinear r R} (hg : g ∈ upperUnipotent r R) :
    GroupScheme.GeneralLinear.diagonalMatrixUnits R t * g *
      (GroupScheme.GeneralLinear.diagonalMatrixUnits R t)⁻¹ ∈ upperUnipotent r R := by
  have happ (a b : Fin r) :
      ((GroupScheme.GeneralLinear.diagonalMatrixUnits R t * g *
        (GroupScheme.GeneralLinear.diagonalMatrixUnits R t)⁻¹ : GeneralLinear r R) :
          Matrix (Fin r) (Fin r) R) a b =
        (t a : R) * (g : Matrix (Fin r) (Fin r) R) a b * (((t b)⁻¹ : Rˣ) : R) := by
    rw [← map_inv, Units.val_mul, Units.val_mul, GroupScheme.GeneralLinear.diagonalMatrixUnits_val,
      GroupScheme.GeneralLinear.diagonalMatrixUnits_val, Matrix.mul_diagonal, Matrix.diagonal_mul]
    rfl
  refine ⟨fun a b hba => ?_, fun a => ?_⟩
  · have hba' : b < a := hba
    change ((_ : GeneralLinear r R) : Matrix (Fin r) (Fin r) R) a b = 0
    rw [happ, hg.1 hba', mul_zero, zero_mul]
  · rw [happ, hg.2 a, mul_one, Units.mul_inv]

variable {K : Type u} [Field K] [NumberField K] {n : ℕ} [NeZero n] {r : ℕ}
  {A : Type w} [CommGroup A]
  (D : RestrictedProductCocycleData (adelicTameLinearLevel (kpNumberFieldIntegralRings (K := K))
    (kpNumberFieldTamePlaces (K := K) n) r) A)
  (c : ℤ) {Hs : Subgroup D.cocycle.Extension} (hc : kpPowerCenterPreimage D c ≤ Hs)
  (hB : Hs ≤ borelPreimage (kpNumberFieldAdelicProjection D))
  {ω : kpPowerCenterPreimage D c →* ℂˣ} {ω' : Hs →* ℂˣ} {l : Fin r → ℝ}
  {f : D.cocycle.Extension → ℂ}

include hc in
/-- **The power-center law in norm.** For `f` with the left law of `ω'` on `Hs ⊇ H̃_{n,𝔸} Z̃_𝔸`,
where `ω'` restricts to `ω` and `|ω|` has exponent `l`, left translation by an element of
`H̃_{n,𝔸} Z̃_𝔸` over `diag(t)` multiplies `‖f‖` by `∏ᵢ |tᵢ|^(lᵢ + ρᵢ)`. -/
theorem norm_mul_of_mem_kpPowerCenterPreimage
    (hω' : ∀ m : kpPowerCenterPreimage D c, ω' ⟨m, hc m.2⟩ = ω m)
    (hl : IsKPEisensteinExponent D c ω l)
    (htor : ∀ (m : Hs) (e : D.cocycle.Extension), f (m * e) =
      (ω' m : ℂ) * (borelHalfModulus (kpNumberFieldAdelicProjection D) ⟨m, hB m.2⟩ : ℂ) * f e)
    {m : D.cocycle.Extension} (hm : m ∈ kpPowerCenterPreimage D c) (t : Fin r → Ideles K)
    (hmt : kpNumberFieldAdelicProjection D m =
      GroupScheme.GeneralLinear.diagonalMatrixUnits (AdeleRing (𝓞 K) K) t)
    (e : D.cocycle.Extension) :
    ‖f (m * e)‖ =
      (∏ i, ((IdeleAbsoluteValue.full K (t i) : ℝ≥0) : ℝ) ^ (l i + borelRho r i)) * ‖f e‖ := by
  let p := kpNumberFieldAdelicProjection D
  have hmod : ‖(borelHalfModulus p ⟨m, hB (hc hm)⟩ : ℂ)‖ =
      ∏ i, ((IdeleAbsoluteValue.full K (t i) : ℝ≥0) : ℝ) ^ borelRho r i := by
    have hcast : p.subgroupComap _ ⟨m, hB (hc hm)⟩ =
        ⟨(borelDiagonal K r t).val, (BlockShape.singletons_mem_parabolic_iff _ _).mpr
          (borelDiagonal K r t).2⟩ := Subtype.ext hmt
    change ‖(parabolicHalfCharacter K (BlockShape.singletons r)
      (p.subgroupComap _ ⟨m, hB (hc hm)⟩) : ℂ)‖ = _
    rw [hcast]
    exact norm_parabolicHalfCharacter_borelDiagonal K r t
  have hω : ‖(ω' ⟨m, hc hm⟩ : ℂ)‖ = ∏ i, ((IdeleAbsoluteValue.full K (t i) : ℝ≥0) : ℝ) ^ l i := by
    rw [hω' ⟨m, hm⟩]
    exact hl ⟨m, hm⟩ t hmt
  rw [htor ⟨m, hc hm⟩ e, norm_mul, norm_mul, hmod, hω, ← Finset.prod_mul_distrib]
  congr 1
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [← Real.rpow_add (NNReal.coe_pos.mpr
    (pos_iff_ne_zero.mpr (IdeleAbsoluteValue.full K (t i)).ne_zero))]

include hc in
/-- Under the hypotheses of `norm_mul_of_mem_kpPowerCenterPreimage`, `‖f‖` only depends on the
projection to `GL_r(𝔸_K)`. -/
theorem norm_eq_of_kpNumberFieldAdelicProjection_eq
    (hω' : ∀ m : kpPowerCenterPreimage D c, ω' ⟨m, hc m.2⟩ = ω m)
    (hl : IsKPEisensteinExponent D c ω l)
    (htor : ∀ (m : Hs) (e : D.cocycle.Extension), f (m * e) =
      (ω' m : ℂ) * (borelHalfModulus (kpNumberFieldAdelicProjection D) ⟨m, hB m.2⟩ : ℂ) * f e)
    {x y : D.cocycle.Extension}
    (hxy : kpNumberFieldAdelicProjection D x = kpNumberFieldAdelicProjection D y) :
    ‖f x‖ = ‖f y‖ := by
  have h : kpNumberFieldAdelicProjection D (x * y⁻¹) = 1 := by
    rw [map_mul, map_inv, hxy, mul_inv_cancel]
  have hz := (kpNumberFieldAdelicProjection_eq_one_iff D _).mp h
  have hx : x = inl D.cocycle (x * y⁻¹).left * y := by
    rw [← hz, inv_mul_cancel_right]
  have h1 : kpNumberFieldAdelicProjection D (inl D.cocycle (x * y⁻¹).left) =
      GroupScheme.GeneralLinear.diagonalMatrixUnits (AdeleRing (𝓞 K) K) 1 := by
    rw [kpNumberFieldAdelicProjection_inl, map_one]
  rw [hx, norm_mul_of_mem_kpPowerCenterPreimage D c hc hB hω' hl htor
    (inl_mem_kpPowerCenterPreimage D c _) 1 h1]
  simp

section Sum

variable [∀ v, TopologicalSpace (D.localCocycle v).Extension]
  [∀ v, IsTopologicalGroup (D.localCocycle v).Extension]
  (hA : ∀ a : A, a ^ n = 1)
  (hOpen : ∀ᶠ v in cofinite, IsOpen (D.liftedLevel v : Set (D.localCocycle v).Extension))
  (hπ : ∀ v, IsLocalHomeomorph (projection (D.localCocycle v)))
  (σ : RationalGL K r →* D.cocycle.Extension)
  (hσ : ∀ γ, kpNumberFieldAdelicProjection D (σ γ) = AdelicGL.rational K r γ)

/-- The sum over the rational torus modulo `kpRationalPowerCenterTorus D c σ` of the norms of the
left translates of `f` by the lifts `σ(diag t)`, valued in `[0, ∞]`: the absolute series of
`g ↦ ∑_t f(σ(t) g)`, with `t` running through the representatives `Quotient.out`. -/
def kpRationalTorusNormSum (f : D.cocycle.Extension → ℂ) (x : D.cocycle.Extension) : ℝ≥0∞ :=
  ∑' τ : (Fin r → Kˣ) ⧸ kpRationalPowerCenterTorus D c σ,
    ‖f (σ (GroupScheme.GeneralLinear.diagonalMatrixUnits K (Quotient.out τ)) * x)‖ₑ

include hc in
/-- **Spherical majorant of the sum over the rational torus.** Let `f` be a smooth function
induced from the quasicharacter `ω'` of `Hs ⊇ H̃_{n,𝔸} Z̃_𝔸`, where `ω'` restricts to `ω` and
`|ω|` has exponent `l`. Suppose that for every compact set `C` of ideles only finitely many classes
of rational tuples `t` modulo `kpRationalPowerCenterTorus D c σ` have `f(σ(diag t) e) ≠ 0` for
some `e` over `diag(q) k` with `q ∈ Cʳ` and `k` in the standard maximal compact subgroup. Then
`∑_t ‖f(σ(diag t) x)‖` is bounded by a finite constant times the spherical weight with exponents
`l + ρ` at the projection of `x`. -/
theorem exists_kpRationalTorusNormSum_le_iwasawaWeight
    (hω' : ∀ m : kpPowerCenterPreimage D c, ω' ⟨m, hc m.2⟩ = ω m)
    (hl : IsKPEisensteinExponent D c ω l)
    (hf : f ∈ (letI := D.adelicTopology;
      borelInducedFunctions (kpNumberFieldAdelicProjection D)
        (kpNumberFieldUnipotentLiftFamily D hOpen hπ σ hA hσ) Hs hB ω'))
    (hfin : ∀ C : Set (Ideles K), IsCompact C →
      (QuotientGroup.mk' (kpRationalPowerCenterTorus D c σ) ''
        kpContributingRationalTuples D σ f C).Finite) :
    ∃ M : ℝ≥0∞, M ≠ ⊤ ∧ ∀ x : D.cocycle.Extension,
      kpRationalTorusNormSum D c σ f x ≤
        M * ENNReal.ofReal (iwasawaWeight K r (fun i => l i + borelRho r i)
          (kpNumberFieldAdelicProjection D x)) := by
  let := D.adelicTopology
  let := D.adelic_isTopologicalGroup hOpen
  let p := kpNumberFieldAdelicProjection D
  let U := kpNumberFieldUnipotentLiftFamily D hOpen hπ σ hA hσ
  let T := kpRationalPowerCenterTorus D c σ
  obtain ⟨hcont, _, _, htor, hunip⟩ := (mem_borelInducedFunctions p U _ _ ω' f).mp hf
  have hnorm {x y : D.cocycle.Extension} (h : p x = p y) : ‖f x‖ = ‖f y‖ :=
    norm_eq_of_kpNumberFieldAdelicProjection_eq D c hc hB hω' hl htor h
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
  -- left invariance of `N` under the upper unipotent matrices
  have hNu {u : AdelicGL K r} (hu : u ∈ upperUnipotent r (Adeles K)) (γ : AdelicGL K r) :
      N (u * γ) = N γ := by
    obtain ⟨v, hv, hvp⟩ := upperUnipotent_mem_of_blockUnipotent (H.map p) hblock ⟨u, hu⟩
    change p v = u at hvp
    obtain ⟨e, rfl⟩ := hsurj γ
    rw [← hvp, ← map_mul, hN, hN, hv e]
  -- the power-center law of `N`
  have hNm {m : D.cocycle.Extension} (hm : m ∈ kpPowerCenterPreimage D c) (t : Fin r → Ideles K)
      (hmt : p m = GroupScheme.GeneralLinear.diagonalMatrixUnits (AdeleRing (𝓞 K) K) t)
      (γ : AdelicGL K r) :
      N (p m * γ) =
        (∏ i, ((IdeleAbsoluteValue.full K (t i) : ℝ≥0) : ℝ) ^ (l i + borelRho r i)) * N γ := by
    obtain ⟨e, rfl⟩ := hsurj γ
    rw [← map_mul, hN, hN]
    exact norm_mul_of_mem_kpPowerCenterPreimage D c hc hB hω' hl htor hm t hmt e
  let dm := GroupScheme.GeneralLinear.diagonalMatrixUnits (n := Fin r) (Adeles K)
  let dr : (Fin r → Kˣ) →* D.cocycle.Extension :=
    σ.comp (GroupScheme.GeneralLinear.diagonalMatrixUnits K)
  have hdr (a : Fin r → Kˣ) : p (dr a) = dm (fun i => diagonalUnits K (a i)) := by
    change p (σ _) = _
    rw [hσ]
    apply Units.ext
    ext i j
    simp only [AdelicGL.rational_apply, dm, GroupScheme.GeneralLinear.diagonalMatrixUnits_val,
      Matrix.diagonal_apply]
    split_ifs with hij
    · rfl
    · exact map_zero _
  have hdcomm (a b : Fin r → Ideles K) : dm a * dm b = dm b * dm a := by
    rw [← map_mul, ← map_mul, mul_comm]
  have hNz {z : Fin r → Kˣ} (hz : z ∈ T) (γ : AdelicGL K r) : N (p (dr z) * γ) = N γ := by
    rw [hNm hz (fun i => diagonalUnits K (z i)) (hdr z) γ]
    simp [IdeleAbsoluteValue.full_diagonalUnits]
  -- the sum as a function on `GL_r(𝔸_K)`
  let Φ (γ : AdelicGL K r) : ℝ≥0∞ :=
    ∑' τ : (Fin r → Kˣ) ⧸ T, ENNReal.ofReal (N (p (dr (Quotient.out τ)) * γ))
  have hΦ (x : D.cocycle.Extension) : kpRationalTorusNormSum D c σ f x = Φ (p x) := by
    refine tsum_congr fun τ => ?_
    rw [← map_mul, hN, ofReal_norm]
    rfl
  have hΦu {u : AdelicGL K r} (hu : u ∈ upperUnipotent r (Adeles K)) (γ : AdelicGL K r) :
      Φ (u * γ) = Φ γ := by
    refine tsum_congr fun τ => ?_
    congr 1
    have hconj : dm (fun i => diagonalUnits K ((Quotient.out τ) i)) * u *
        (dm (fun i => diagonalUnits K ((Quotient.out τ) i)))⁻¹ ∈ upperUnipotent r (Adeles K) :=
      diagonalMatrixUnits_conj_mem_upperUnipotent _ hu
    rw [hdr, ← hNu hconj (dm _ * γ)]
    congr 1
    group
  have hΦd (a : Fin r → Kˣ) (γ : AdelicGL K r) : Φ (p (dr a) * γ) = Φ γ := by
    have hterm (τ : (Fin r → Kˣ) ⧸ T) :
        N (p (dr (Quotient.out τ)) * (p (dr a) * γ)) =
          N (p (dr (Quotient.out (τ * QuotientGroup.mk a))) * γ) := by
      set τ' := τ * (QuotientGroup.mk a : (Fin r → Kˣ) ⧸ T)
      have hz : (Quotient.out τ * a)⁻¹ * Quotient.out τ' ∈ T := by
        apply QuotientGroup.eq.mp
        rw [QuotientGroup.out_eq', QuotientGroup.mk_mul, QuotientGroup.out_eq']
      have hz' : ((Quotient.out τ * a)⁻¹ * Quotient.out τ')⁻¹ ∈ T := T.inv_mem hz
      have hzz : ((Quotient.out τ * a)⁻¹ * Quotient.out τ')⁻¹ * Quotient.out τ' =
          Quotient.out τ * a := by
        rw [mul_inv_rev, inv_inv, mul_comm, mul_inv_cancel_left]
      rw [← mul_assoc, ← map_mul, ← map_mul, ← hNz hz' (p (dr (Quotient.out τ')) * γ),
        ← mul_assoc, ← map_mul, ← map_mul, hzz]
    change ∑' τ, _ = ∑' τ, _
    simp_rw [hterm]
    exact (Equiv.mulRight (QuotientGroup.mk a : (Fin r → Kˣ) ⧸ T)).tsum_eq
      (fun τ => ENNReal.ofReal (N (p (dr (Quotient.out τ)) * γ)))
  have hΦm {m : D.cocycle.Extension} (hm : m ∈ kpPowerCenterPreimage D c) (t : Fin r → Ideles K)
      (hmt : p m = dm t) (γ : AdelicGL K r) :
      Φ (p m * γ) = ENNReal.ofReal
        (∏ i, ((IdeleAbsoluteValue.full K (t i) : ℝ≥0) : ℝ) ^ (l i + borelRho r i)) * Φ γ := by
    rw [← ENNReal.tsum_mul_left]
    refine tsum_congr fun τ => ?_
    rw [← ENNReal.ofReal_mul (Finset.prod_nonneg fun i _ => Real.rpow_nonneg (NNReal.coe_nonneg _) _),
      ← hNm hm t hmt, ← mul_assoc, ← mul_assoc, hdr, hmt, hdcomm]
  -- boundedness on a compact set of representatives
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
  have hbound (τ : (Fin r → Kˣ) ⧸ T) : ∃ B : ℝ, ∀ γ ∈ G₀, N (p (dr (Quotient.out τ)) * γ) ≤ B := by
    obtain ⟨B, hB⟩ := (hG₀.image (hNc.comp (continuous_const.mul continuous_id))).bddAbove
    exact ⟨B, fun γ hγ => hB ⟨γ, hγ, rfl⟩⟩
  choose Bd hBd using hbound
  let T₀ := QuotientGroup.mk' T '' kpContributingRationalTuples D σ f C
  have hT₀ : T₀.Finite := hfin C hC
  have hΦ₀ (γ : AdelicGL K r) (hγ : γ ∈ G₀) :
      Φ γ ≤ ∑ τ ∈ hT₀.toFinset, ENNReal.ofReal (Bd τ) := by
    change (∑' τ : (Fin r → Kˣ) ⧸ T, ENNReal.ofReal (N (p (dr (Quotient.out τ)) * γ))) ≤ _
    rw [tsum_eq_sum (s := hT₀.toFinset)]
    · exact Finset.sum_le_sum fun τ _ => ENNReal.ofReal_le_ofReal (hBd τ γ hγ)
    · intro τ hτ
      rw [Set.Finite.mem_toFinset] at hτ
      by_contra hne
      apply hτ
      obtain ⟨_, ⟨q, hq, rfl⟩, k, hk, rfl⟩ := hγ
      obtain ⟨e, he⟩ := hsurj ((borelDiagonal K r q).val * k)
      refine ⟨Quotient.out τ, ⟨q, hq, k, hk, e, he, ?_⟩, QuotientGroup.out_eq' τ⟩
      intro h0
      apply hne
      have h1 : N (p (dr (Quotient.out τ)) * p e) = 0 := by
        rw [← map_mul, hN]
        change ‖f (σ _ * e)‖ = 0
        rw [h0, norm_zero]
      rw [he] at h1
      exact (congrArg ENNReal.ofReal h1).trans ENNReal.ofReal_zero
  refine ⟨∑ τ ∈ hT₀.toFinset, ENNReal.ofReal (Bd τ),
    ENNReal.sum_ne_top.mpr fun τ _ => ENNReal.ofReal_ne_top, fun x => ?_⟩
  -- the Iwasawa decomposition of `p x`
  obtain ⟨b, k, hx, hb, hk⟩ := exists_isStandardIwasawaFactorization K r (p x)
  let b₀ : upperTriangularSubgroup r (Adeles K) := ⟨b, hb⟩
  let t (i : Fin r) : Ideles K := upperTriangularDiagonal K r b₀ i
  have hunitri : b * (borelDiagonal K r t).val⁻¹ ∈ upperUnipotent r (Adeles K) := by
    change (b * (borelDiagonal K r t).val⁻¹).val.IsUpperTriangular ∧
      ∀ i, (b * (borelDiagonal K r t).val⁻¹).val i i = 1
    change IsUnitriangular ((b * (GroupScheme.GeneralLinear.diagonalMatrixUnits (Adeles K) t)⁻¹).val)
    rw [← map_inv, Units.val_mul, GroupScheme.GeneralLinear.diagonalMatrixUnits_val]
    exact isUnitriangular_mul_diagonal hb t (fun _ => rfl)
  choose a s q hq hts hnorms using fun i => hcover (t i)
  obtain ⟨m, hm⟩ := hsurj (dm (s ^ n))
  change p m = dm (s ^ n) at hm
  have hmc : m ∈ kpPowerCenterPreimage D c := by
    change p m ∈ kpPowerCenterImage K r n c
    refine ⟨s ^ n, ?_, hm.symm⟩
    exact pi_mem_scalarPiSubgroup fun i => ⟨s i, rfl⟩
  have hpx : p x = (b * (borelDiagonal K r t).val⁻¹) * (p (dr a) * (p m * (dm q * k))) := by
    have ht : t = ((fun i => diagonalUnits K (a i)) * s ^ n) * q := funext hts
    have hdm : (borelDiagonal K r t).val =
        (dm (fun i => diagonalUnits K (a i)) * dm (s ^ n)) * dm q := by
      change dm t = _
      rw [ht, map_mul, map_mul]
    rw [hx, hdr, hm, hdm]
    group
  have hweight : (∏ i, ((IdeleAbsoluteValue.full K ((s ^ n) i) : ℝ≥0) : ℝ) ^
      (l i + borelRho r i)) = iwasawaWeight K r (fun i => l i + borelRho r i) (p x) := by
    rw [hx, iwasawaWeight_borel_mul_compact K r _ b₀ ⟨k, hk⟩]
    apply Finset.prod_congr rfl
    intro i _
    change ((IdeleAbsoluteValue.full K (s i ^ n) : ℝ≥0) : ℝ) ^ _ = _
    rw [hnorms i]
    rfl
  have hG : dm q * k ∈ G₀ := Set.mul_mem_mul ⟨q, fun i _ => hq i, rfl⟩ hk
  rw [← hweight, hΦ, hpx, hΦu hunitri, hΦd, hΦm hmc _ hm,
    mul_comm (∑ τ ∈ hT₀.toFinset, ENNReal.ofReal (Bd τ))]
  gcongr
  exact hΦ₀ _ hG

end Sum

end Langlands.KazhdanPatterson
