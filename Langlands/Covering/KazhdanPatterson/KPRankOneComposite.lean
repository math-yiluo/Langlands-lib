import Langlands.Covering.KazhdanPatterson.KPRankOneTestVectors
import Langlands.Covering.KazhdanPatterson.KPRankOneRegular
import Langlands.Covering.KazhdanPatterson.KPRankOneResidueExpansion
import Langlands.Covering.KazhdanPatterson.KPSimpleCongruence
import Langlands.Covering.KazhdanPatterson.KPSimpleCompositeScalar

/-! # The rank-one composite of canonical intertwiners on test vectors -/

noncomputable section

namespace Langlands.KazhdanPatterson

open GeneralLinear (BlockShape permutation transvectionUnit upperUnipotent)
open GeneralLinear.BlockShape (singletons singletonLevi)
open GeneralLinear.Iwasawa (IsUniformizingElement diagonalUnits exponent torus)
open NormalizedTwoCocycle.Extension (inl projection projection_sectionMap sectionMap)
open Conductor (principalLevelSubgroup)
open Conductor.UnramifiedPrincipalSeries (ord valuation_eq_pow_ord)
open MeasureTheory

attribute [local instance] trivialCoefficientAction

universe u

section Cover

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {s n : ℕ} {σ : CentralTwoCocycle (GeneralLinear (s + 1) F) (rootsOfUnity n F)}
  {D : LocalSplitData (projection σ)} {ε : FaithfulCoefficientCharacter (rootsOfUnity n F)}
  (hn : (n : F) ≠ 0)

local notation "T̃" => leviPreimage (singletons (s + 1)) σ

/-- The inner point of the composite: for lifts `g₁, g₂` of the simple reflection,
    `S(g₂⁻¹ ũ(u) g₁⁻¹ ũ(t)) = ε(g₁ g₂)⁻¹ S(ũ⁻(u) ũ(t))`. -/
theorem KPPrincipalSeriesCharacter.scalarValue_inv_mul_inv_mul (P : KPPrincipalSeriesCharacter σ D ε)
    (v : letI := D.topology; (P.principalSeries hn).obj) {i : Fin s} {g₁ g₂ : σ.Extension}
    (h₁ : projection σ g₁ = permutation (s + 1) F (simpleSwap i))
    (h₂ : projection σ g₂ = permutation (s + 1) F (simpleSwap i)) (u t : F) :
    P.scalarValue hn v (g₂⁻¹ * kpTransvectionPowerLift σ (simpleSwap_castSucc_ne_succ i) u *
        (g₁⁻¹ * kpTransvectionPowerLift σ (simpleSwap_castSucc_ne_succ i) t)) =
      (ε.val (g₁ * g₂).left : ℂ)⁻¹ *
        P.scalarValue hn v (kpTransvectionPowerLift σ (simpleSwap_castSucc_ne_succ i).symm u *
          kpTransvectionPowerLift σ (simpleSwap_castSucc_ne_succ i) t) := by
  have h12 : projection σ (g₁ * g₂) = permutation (s + 1) F 1 := by
    rw [map_mul, h₁, h₂, ← map_mul, simpleSwap, Equiv.swap_mul_self]
  have hz := eq_inl_of_projection_eq_one h12
  set a := (g₁ * g₂).left
  have e : g₂⁻¹ * kpTransvectionPowerLift σ (simpleSwap_castSucc_ne_succ i) u *
        (g₁⁻¹ * kpTransvectionPowerLift σ (simpleSwap_castSucc_ne_succ i) t) =
      inl σ a⁻¹ *
        (kpTransvectionPowerLift σ (simpleSwap_castSucc_ne_succ i).symm u *
          kpTransvectionPowerLift σ (simpleSwap_castSucc_ne_succ i) t) := by
    have e1 : g₂⁻¹ * kpTransvectionPowerLift σ (simpleSwap_castSucc_ne_succ i) u *
          (g₁⁻¹ * kpTransvectionPowerLift σ (simpleSwap_castSucc_ne_succ i) t) =
        (g₂⁻¹ * kpTransvectionPowerLift σ (simpleSwap_castSucc_ne_succ i) u * g₂) * (g₁ * g₂)⁻¹ *
          kpTransvectionPowerLift σ (simpleSwap_castSucc_ne_succ i) t := by
      group
    rw [e1, inv_mul_kpTransvectionPowerLift_mul_of_simpleSwap σ h₂ u, hz, ← map_inv]
    rw [inl_mul_comm a⁻¹ (kpTransvectionPowerLift σ (simpleSwap_castSucc_ne_succ i).symm u *
      kpTransvectionPowerLift σ (simpleSwap_castSucc_ne_succ i) t)]
    rw [mul_assoc, inl_mul_comm a⁻¹ (kpTransvectionPowerLift σ (simpleSwap_castSucc_ne_succ i) t),
      ← mul_assoc]
  rw [e, KPPrincipalSeriesCharacter.scalarValue_inl_mul hn, map_inv, Units.val_inv_eq_inv_val]

/-- The rank-one Bruhat decomposition on scalar values: for `t ≠ 0` and `p = 1 + u t ≠ 0`,
    `S(ũ⁻(u) ũ(t)) = S(W_{-t/p} W_t ũ⁻(u/p))`. -/
theorem KPPrincipalSeriesCharacter.scalarValue_symm_mul_eq (P : KPPrincipalSeriesCharacter σ D ε)
    (v : letI := D.topology; (P.principalSeries hn).obj) (i : Fin s) (u : F) (t p : Fˣ)
    (hp : (p : F) = 1 + u * t) :
    P.scalarValue hn v (kpTransvectionPowerLift σ (simpleSwap_castSucc_ne_succ i).symm u *
        kpTransvectionPowerLift σ (simpleSwap_castSucc_ne_succ i) (t : F)) =
      P.scalarValue hn v (((kpSimpleWeylTorus σ hn i t p : T̃) : σ.Extension) *
        kpTransvectionPowerLift σ (simpleSwap_castSucc_ne_succ i).symm (u / (p : F))) := by
  have hlt : i.castSucc < i.succ := Fin.castSucc_lt_succ
  rw [kpTransvectionPowerLift_symm_mul_eq σ hn i u t p hp, mul_assoc,
    P.scalarValue_unipotent_mul hn v (kpTransvectionPowerLift_mem_kpWhittakerSubgroup σ hn D hlt _)]
  rfl

variable {ϖ : Fˣ} (hϖ : IsUniformizingElement (ValuativeRel.valuation F) ϖ)

local notation "𝒱" => ValuativeRel.valuation F

include hϖ in
/-- Scalar values of the unramified section of a test vector at a torus element times a lower
    root lift. -/
theorem KPPrincipalSeriesCharacter.scalarValue_unramifiedSection_testVector
    (P : KPPrincipalSeriesCharacter σ D ε) (f fN : letI := D.topology; (P.principalSeries hn).obj)
    (i : Fin s) (N : ℕ)
    (hfN : ∀ (m : T̃) (y : F), P.scalarValue hn fN ((m : σ.Extension) *
        kpTransvectionPowerLift σ (simpleSwap_castSucc_ne_succ i).symm y) =
      if 𝒱 y ≤ 𝒱 (ϖ : F) ^ N then P.scalarValue hn f m else 0)
    (z : Fin (s + 1) → ℂˣ) (m : T̃) (y : F) :
    (KPPrincipalSeriesCharacter.unramifiedTwist (σ := σ) (D := D) hϖ P z).scalarValue hn
        (P.unramifiedSectionEquiv hϖ hn z fN) ((m : σ.Extension) *
          kpTransvectionPowerLift σ (simpleSwap_castSucc_ne_succ i).symm y) =
      if 𝒱 y ≤ 𝒱 (ϖ : F) ^ N then
        (kpUnramifiedIwasawaMultiplier hϖ z (projection σ (m : σ.Extension)) : ℂ) *
          P.scalarValue hn f m
      else 0 := by
  rw [P.unramifiedSectionEquiv_scalarValue hϖ hn z, hfN]
  split_ifs with hy
  · congr 2
    rw [kpUnramifiedMultiplier, map_mul, projection_kpTransvectionPowerLift σ hn]
    apply kpUnramifiedIwasawaMultiplier_mul_integral
    have hk := transvectionUnit_mem_principalLevelSubgroup hϖ
      (simpleSwap_castSucc_ne_succ i).symm hy
    have h0 := Conductor.principalLevelSubgroup_antitone F s (Nat.zero_le N) hk
    rwa [Conductor.principalLevelSubgroup_zero] at h0
  · rw [mul_zero]

end Cover

section Canonical

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {s n : ℕ} {σ : CentralTwoCocycle (GeneralLinear (s + 1) F) (rootsOfUnity n F)}
  {D : LocalSplitData (projection σ)} {ε : FaithfulCoefficientCharacter (rootsOfUnity n F)}
  {ϖ : Fˣ} {hϖ : IsUniformizingElement (ValuativeRel.valuation F) ϖ}
  {hn : (n : F) ≠ 0}
  {H : Fˣ →* Fˣ →* rootsOfUnity n F} {c : ℤ} {hA : ∀ a : rootsOfUnity n F, a ^ n = 1}
  {hσ : ∀ t v : Fin (s + 1) → Fˣ, σ (diagonalUnits t, diagonalUnits v) = torusPairing H c t v}
  {μF : @MeasureTheory.Measure F (borel F)}
  (hμF : letI : MeasurableSpace F := borel F; μF.IsAddHaarMeasure)
  (hex : KPRegularizedFamiliesExist (D := D) (ε := ε) hϖ hn H c hA hσ μF)

local notation "T̃" => leviPreimage (singletons (s + 1)) σ
local notation "𝒱" => ValuativeRel.valuation F
local notation "absF" => LocalField.residueNormalizedAbsoluteValue F

omit [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
/-- The regularizing factor of a simple reflection is the inverse Tate factor of its root. -/
theorem kpIntertwiningRegularizingFactor_simpleSwap (i : Fin s)
    (χ : Fin (s + 1) → Fin (s + 1) → Fˣ →* ℂˣ) :
    kpIntertwiningRegularizingFactor ϖ (simpleSwap i) χ =
      kpInverseTateFactor ϖ (χ i.castSucc i.succ) := by
  rw [kpIntertwiningRegularizingFactor, permutationInversions_simpleSwap, Finset.prod_singleton]

/-- In the convergence chamber the canonical map of a lift of a simple reflection is the inverse
    Tate factor of the root times the convergent integral over the root group. -/
theorem kpCanonicalScalarFamily_simpleSwap_eq_integral (X : KPPrincipalSeriesCharacter σ D ε)
    (i : Fin s) {g : σ.Extension} (hg : projection σ g = permutation (s + 1) F (simpleSwap i))
    (z : Fin (s + 1) → ℂˣ)
    (hz : z ∈ kpUnramifiedConvergenceChamber hϖ X H c hA hσ (simpleSwap i))
    (u : letI := D.topology; ((KPPrincipalSeriesCharacter.unramifiedTwist (σ := σ) (D := D) hϖ X
      z).principalSeries hn).obj)
    (x : σ.Extension) :
    letI : MeasurableSpace F := borel F
    Integrable (fun t => (KPPrincipalSeriesCharacter.unramifiedTwist (σ := σ) (D := D) hϖ X
        z).scalarValue hn u (g⁻¹ * kpTransvectionPowerLift σ (simpleSwap_castSucc_ne_succ i) t * x))
      μF ∧
    kpCanonicalScalarFamily hϖ hn H c hA hσ μF hμF hex X hg z
        ((KPPrincipalSeriesCharacter.unramifiedTwist (σ := σ) (D := D) hϖ X z).scalarValue hn u) x =
      kpInverseTateFactor ϖ (kpUnramifiedRootCharacters hϖ X H c hA hσ z i.castSucc i.succ) *
        ∫ t, (KPPrincipalSeriesCharacter.unramifiedTwist (σ := σ) (D := D) hϖ X z).scalarValue hn u
          (g⁻¹ * kpTransvectionPowerLift σ (simpleSwap_castSucc_ne_succ i) t * x) ∂μF := by
  let _ : MeasurableSpace F := borel F
  have : μF.IsAddHaarMeasure := hμF
  obtain ⟨μ, R, hμ, hR⟩ := hex.exists hμF X hg
  have hμ' := eq_kpInversionMeasure hg μF μ hμ
  obtain ⟨I, hI, hRI⟩ := hR.2 z hz
  obtain ⟨hint, hval⟩ := hI u x
  rw [hμ'] at hint hval
  refine ⟨(integrable_kpInversionMeasure_simpleSwap D hn i hg μF
    (fun y => (KPPrincipalSeriesCharacter.unramifiedTwist (σ := σ) (D := D) hϖ X z).scalarValue hn u
      (g⁻¹ * y * x))).mp hint, ?_⟩
  rw [kpCanonicalScalarFamily_scalarValue hex X hg hμ hR z u, hRI,
    kpIntertwiningRegularizingFactor_simpleSwap]
  erw [KPPrincipalSeriesCharacter.scalarValue_smul_apply hn]
  congr 1
  exact hval.trans (integral_kpInversionMeasure_simpleSwap D hn i hg μF
    (fun y => (KPPrincipalSeriesCharacter.unramifiedTwist (σ := σ) (D := D) hϖ X z).scalarValue hn u
      (g⁻¹ * y * x)))

end Canonical

section Pointwise

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {s n : ℕ} {σ : CentralTwoCocycle (GeneralLinear (s + 1) F) (rootsOfUnity n F)}
  {D : LocalSplitData (projection σ)} {ε : FaithfulCoefficientCharacter (rootsOfUnity n F)}
  (hn : (n : F) ≠ 0)
  (H : Fˣ →* Fˣ →* rootsOfUnity n F) (c : ℤ) (hA : ∀ a : rootsOfUnity n F, a ^ n = 1)
  (hσ : ∀ t v : Fin (s + 1) → Fˣ, σ (diagonalUnits t, diagonalUnits v) = torusPairing H c t v)

local notation "T̃" => leviPreimage (singletons (s + 1)) σ
local notation "𝒱" => ValuativeRel.valuation F

include hσ in
/-- The dilated inner integrand: for `p = 1 + u t ≠ 0`,
    `S(ũ⁻(d⁻¹u) ũ(dt)) = ε(H(p⁻¹, d)) S(W_{-t/p} W_t ũ⁻(d⁻¹u/p))`. -/
theorem KPPrincipalSeriesCharacter.scalarValue_symm_mul_dilate (hskew : ∀ a b, H b a = (H a b)⁻¹)
    (P : KPPrincipalSeriesCharacter σ D ε) (v : letI := D.topology; (P.principalSeries hn).obj)
    (i : Fin s) (u : F) (t d p : Fˣ) (hp : (p : F) = 1 + u * t) :
    P.scalarValue hn v (kpTransvectionPowerLift σ (simpleSwap_castSucc_ne_succ i).symm
        (((d⁻¹ : Fˣ) : F) * u) * kpTransvectionPowerLift σ (simpleSwap_castSucc_ne_succ i)
          ((d * t : Fˣ) : F)) =
      (ε.val (H p⁻¹ d) : ℂ) * P.scalarValue hn v (((kpSimpleWeylTorus σ hn i t p : T̃) :
        σ.Extension) * kpTransvectionPowerLift σ (simpleSwap_castSucc_ne_succ i).symm
          (((d⁻¹ : Fˣ) : F) * u / (p : F))) := by
  have hp' : (p : F) = 1 + ((d⁻¹ : Fˣ) : F) * u * ((d * t : Fˣ) : F) := by
    rw [hp, Units.val_mul, Units.val_inv_eq_inv_val]
    field_simp
  rw [P.scalarValue_symm_mul_eq hn v i _ (d * t) p hp',
    P.scalarValue_kpSimpleWeylTorus_mul_left hn H c hσ hskew v i d t p]

variable {ϖ : Fˣ} (hϖ : IsUniformizingElement (ValuativeRel.valuation F) ϖ)

omit [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
include hϖ in
/-- Dilating the lower root parameter of a test vector shifts its level by the order of the
    dilation. -/
theorem valuation_inv_mul_le_iff (d : Fˣ) (y : F) (N N' : ℕ) (hord : (N' : ℤ) = N + ord hϖ d) :
    𝒱 (((d⁻¹ : Fˣ) : F) * y) ≤ 𝒱 (ϖ : F) ^ N ↔ 𝒱 y ≤ 𝒱 (ϖ : F) ^ N' := by
  have hpos : 0 < 𝒱 (ϖ : F) := GeneralLinear.Iwasawa.valuation_pos _ ϖ
  have hd : 𝒱 ((d⁻¹ : Fˣ) : F) = (𝒱 (ϖ : F) ^ ord hϖ d)⁻¹ := by
    rw [Units.val_inv_eq_inv_val, map_inv₀, valuation_eq_pow_ord hϖ d]
  rw [map_mul, hd, ← zpow_natCast, ← zpow_natCast, hord, zpow_add₀ hpos.ne', mul_comm,
    ← div_eq_mul_inv, div_le_iff₀ (zpow_pos hpos _)]

include hϖ in
/-- Scalar values of unramified sections of test vectors at a dilated lower root parameter. -/
theorem KPPrincipalSeriesCharacter.scalarValue_unramifiedSection_testVector_dilate
    (P : KPPrincipalSeriesCharacter σ D ε) (f : letI := D.topology; (P.principalSeries hn).obj)
    (fN : ℕ → (letI := D.topology; (P.principalSeries hn).obj)) (i : Fin s) (N₀ : ℕ)
    (hfN : ∀ N, N₀ ≤ N → ∀ (m : T̃) (y : F), P.scalarValue hn (fN N) ((m : σ.Extension) *
        kpTransvectionPowerLift σ (simpleSwap_castSucc_ne_succ i).symm y) =
      if 𝒱 y ≤ 𝒱 (ϖ : F) ^ N then P.scalarValue hn f m else 0)
    (z : Fin (s + 1) → ℂˣ) (m : T̃) (y : F) (d : Fˣ) (N N' : ℕ) (hN : N₀ ≤ N) (hN' : N₀ ≤ N')
    (hord : (N' : ℤ) = N + ord hϖ d) :
    (KPPrincipalSeriesCharacter.unramifiedTwist (σ := σ) (D := D) hϖ P z).scalarValue hn
        (P.unramifiedSectionEquiv hϖ hn z (fN N)) ((m : σ.Extension) *
          kpTransvectionPowerLift σ (simpleSwap_castSucc_ne_succ i).symm (((d⁻¹ : Fˣ) : F) * y)) =
      (KPPrincipalSeriesCharacter.unramifiedTwist (σ := σ) (D := D) hϖ P z).scalarValue hn
        (P.unramifiedSectionEquiv hϖ hn z (fN N')) ((m : σ.Extension) *
          kpTransvectionPowerLift σ (simpleSwap_castSucc_ne_succ i).symm y) := by
  rw [P.scalarValue_unramifiedSection_testVector hn hϖ f (fN N) i N (hfN N hN),
    P.scalarValue_unramifiedSection_testVector hn hϖ f (fN N') i N' (hfN N' hN')]
  simp only [valuation_inv_mul_le_iff hϖ d y N N' hord]

include hA in
/-- The central collapse on scalar values: if `p⁻¹ = wⁿ`, then
    `S(W_{-t/p} W_t y) = |w|ⁿ χ(w) S(y)`. -/
theorem KPPrincipalSeriesCharacter.scalarValue_kpSimpleWeylTorus_of_inv_eq_pow
    (P : KPPrincipalSeriesCharacter σ D ε) (v : letI := D.topology; (P.principalSeries hn).obj)
    (i : Fin s) (t p w : Fˣ) (hp : p⁻¹ = w ^ n) (y : σ.Extension) :
    P.scalarValue hn v (((kpSimpleWeylTorus σ hn i t p : T̃) : σ.Extension) * y) =
      (LocalField.residueNormalizedAbsoluteValue F (w : F) : ℂ) ^ n *
        (kpRootPowerCharacter σ H c n hA hσ P.centralCharacter i.castSucc i.succ w : ℂ) *
        P.scalarValue hn v y := by
  have h := kpSimpleWeylLift_mul_of_inv_eq_pow σ H c hA hσ hn i t p w hp
  change P.scalarValue hn v ((kpSimpleWeylLift σ i (-(t / p)) * kpSimpleWeylLift σ i t) * y) = _
  rw [h, P.scalarValue_kpTorusPowerSection_mul hn H c hA hσ v i w y]

end Pointwise

section Orthogonality

variable {F : Type u} [Field F] {n : ℕ}

open Classical in
/-- Orthogonality of the pairing over representatives of `Fˣ / Fˣⁿ`: the sum of `ε(H(x, d))` over
    the representatives `d` is their number if `x` is an `n`-th power and `0` otherwise. -/
theorem sum_pairing_representatives (H : Fˣ →* Fˣ →* rootsOfUnity n F)
    (hA : ∀ a : rootsOfUnity n F, a ^ n = 1)
    (hrad : ∀ a, (∀ b, H a b = 1) ↔ ∃ v : Fˣ, v ^ n = a)
    (ε : FaithfulCoefficientCharacter (rootsOfUnity n F)) (R : Finset Fˣ)
    (hR : ∀ q : Fˣ ⧸ (powMonoidHom n : Fˣ →* Fˣ).range,
      ∃! ξ : Fˣ, ξ ∈ R ∧ (QuotientGroup.mk ξ : Fˣ ⧸ (powMonoidHom n : Fˣ →* Fˣ).range) = q)
    (x : Fˣ) :
    ∑ d ∈ R, (ε.val (H x d) : ℂ) = if ∃ v : Fˣ, v ^ n = x then (R.card : ℂ) else 0 := by
  classical
  split_ifs with hx
  · have h1 : ∀ d, H x d = 1 := (hrad x).mpr hx
    simp [h1]
  · obtain ⟨b, hb⟩ : ∃ b, H x b ≠ 1 := by
      by_contra h
      push Not at h
      exact hx ((hrad x).mp h)
    let K := (powMonoidHom n : Fˣ →* Fˣ).range
    let ψ : Fˣ →* ℂˣ := ε.val.comp (H x)
    have hψ : K ≤ ψ.ker := by
      rintro _ ⟨w, rfl⟩
      rw [MonoidHom.mem_ker]
      simp only [ψ, MonoidHom.comp_apply, powMonoidHom_apply, map_pow]
      rw [← map_pow, hA, map_one]
    let ψ' : Fˣ ⧸ K →* ℂˣ := QuotientGroup.lift K ψ hψ
    have hsurj : Function.Surjective (fun d : R => (QuotientGroup.mk d.val : Fˣ ⧸ K)) := by
      intro q
      obtain ⟨ξ, ⟨hξR, hξ⟩, -⟩ := hR q
      exact ⟨⟨ξ, hξR⟩, hξ⟩
    have : Finite (Fˣ ⧸ K) := Finite.of_surjective _ hsurj
    let _ : Fintype (Fˣ ⧸ K) := Fintype.ofFinite _
    have hsum : ∑ d ∈ R, (ε.val (H x d) : ℂ) = ∑ q : Fˣ ⧸ K, ((ψ' q : ℂˣ) : ℂ) := by
      refine Finset.sum_bij (fun d _ => (QuotientGroup.mk d : Fˣ ⧸ K)) (fun _ _ => Finset.mem_univ _)
        (fun d₁ h₁ d₂ h₂ h => ?_) (fun q _ => ?_) (fun d _ => rfl)
      · obtain ⟨ξ, -, huniq⟩ := hR (QuotientGroup.mk d₁)
        exact (huniq d₁ ⟨h₁, rfl⟩).trans (huniq d₂ ⟨h₂, h.symm⟩).symm
      · obtain ⟨ξ, ⟨hξR, hξ⟩, -⟩ := hR q
        exact ⟨ξ, hξR, hξ⟩
    have hne : (Units.coeHom ℂ).comp ψ' ≠ 1 := by
      intro h
      have h' := congrArg (fun φ : (Fˣ ⧸ K) →* ℂ => φ (QuotientGroup.mk b)) h
      simp only [MonoidHom.comp_apply, Units.coeHom_apply, MonoidHom.one_apply, ψ',
        QuotientGroup.lift_mk, ψ] at h'
      exact hb (ε.property (Units.ext (by rw [h', map_one, Units.val_one])))
    rw [hsum]
    exact sum_hom_units_eq_zero _ hne

end Orthogonality

section NullPoints

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {ϖ : Fˣ} (hϖ : IsUniformizingElement (ValuativeRel.valuation F) ϖ)

local notation "absF" => LocalField.residueNormalizedAbsoluteValue F
local notation "𝒱" => ValuativeRel.valuation F

include hϖ in
theorem residueAbs_uniformizer_lt_one : absF (ϖ : F) < 1 := by
  have h := residueAbs_lt_of_valuation_lt (x := (ϖ : F)) (y := 1) (by rw [map_one]; exact hϖ.1)
  rwa [map_one] at h

include hϖ in
/-- Points are null for an additive Haar measure on a nonarchimedean local field. -/
theorem measure_singleton_eq_zero [MeasurableSpace F] [BorelSpace F] (μF : Measure F)
    [μF.IsAddHaarMeasure] (x : F) : μF {x} = 0 := by
  have hle (k : ℕ) : μF {x} ≤ ENNReal.ofReal (absF (ϖ : F) ^ (k : ℤ) *
      μF.real (uniformizerBall ϖ 0)) := by
    rw [← measureReal_uniformizerBall (ϖ := ϖ) μF, ofReal_measureReal
      (isCompact_uniformizerBall (ϖ := ϖ) (k : ℤ)).measure_lt_top.ne]
    calc μF {x} ≤ μF ((fun y => y + -x) ⁻¹' uniformizerBall ϖ (k : ℤ)) := by
          apply measure_mono
          intro y hy
          rw [Set.mem_singleton_iff] at hy
          subst hy
          simp only [Set.mem_preimage, add_neg_cancel]
          exact zero_mem_uniformizerBall (ϖ := ϖ) _
      _ = μF (uniformizerBall ϖ (k : ℤ)) := measure_preimage_add_right μF (-x) _
  have hpos := residueAbs_uniformizer_pos (ϖ := ϖ) (F := F)
  have hlt := residueAbs_uniformizer_lt_one hϖ
  have ht : Filter.Tendsto (fun k : ℕ => ENNReal.ofReal (absF (ϖ : F) ^ (k : ℤ) *
      μF.real (uniformizerBall ϖ 0))) Filter.atTop (nhds 0) := by
    rw [← ENNReal.ofReal_zero]
    apply ENNReal.tendsto_ofReal
    have h0 := (tendsto_pow_atTop_nhds_zero_of_lt_one hpos.le hlt).mul_const
      (μF.real (uniformizerBall ϖ 0))
    rw [zero_mul] at h0
    simpa only [zpow_natCast] using h0
  exact le_antisymm (ge_of_tendsto' ht hle) zero_le

end NullPoints

section Averaging

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]

local notation "absF" => LocalField.residueNormalizedAbsoluteValue F
local notation "𝒱" => ValuativeRel.valuation F

open Classical in
/-- The weight `G(p) = |w|ⁿ χ(w)` when `p wⁿ = 1` for some unit `w`, and `0` otherwise. -/
def kpPowerClassWeight (n : ℕ) (χ : Fˣ →* ℂˣ) (p : F) : ℂ :=
  if h : ∃ w : Fˣ, p * (w : F) ^ n = 1 then
    (absF (h.choose : F) : ℂ) ^ n * (χ h.choose : ℂ)
  else 0

variable {s n : ℕ} {σ : CentralTwoCocycle (GeneralLinear (s + 1) F) (rootsOfUnity n F)}
  {D : LocalSplitData (projection σ)} {ε : FaithfulCoefficientCharacter (rootsOfUnity n F)}
  {ϖ : Fˣ} {hϖ : IsUniformizingElement (ValuativeRel.valuation F) ϖ}
  {hn : (n : F) ≠ 0}
  {H : Fˣ →* Fˣ →* rootsOfUnity n F} {c : ℤ} {hA : ∀ a : rootsOfUnity n F, a ^ n = 1}
  {hσ : ∀ t v : Fin (s + 1) → Fˣ, σ (diagonalUnits t, diagonalUnits v) = torusPairing H c t v}
  {μF : @MeasureTheory.Measure F (borel F)}
  (hμF : letI : MeasurableSpace F := borel F; μF.IsAddHaarMeasure)
  (hex : KPRegularizedFamiliesExist (D := D) (ε := ε) hϖ hn H c hA hσ μF)

local notation "T̃" => leviPreimage (singletons (s + 1)) σ

/-- The canonical map of `g₂` at the point `g₁⁻¹ ũ(d t)`, multiplied by `|d|`, as an integral of
    the dilated inner integrand. -/
theorem kpCanonicalScalarFamily_dilate_eq_integral (X : KPPrincipalSeriesCharacter σ D ε)
    (i : Fin s) {g₁ g₂ : σ.Extension}
    (h₁ : projection σ g₁ = permutation (s + 1) F (simpleSwap i))
    (h₂ : projection σ g₂ = permutation (s + 1) F (simpleSwap i)) (z : Fin (s + 1) → ℂˣ)
    (hz : z ∈ kpUnramifiedConvergenceChamber hϖ X H c hA hσ (simpleSwap i))
    (v : letI := D.topology; ((KPPrincipalSeriesCharacter.unramifiedTwist (σ := σ) (D := D) hϖ X
      z).principalSeries hn).obj) (t d : Fˣ) :
    letI : MeasurableSpace F := borel F
    Integrable (fun u => (KPPrincipalSeriesCharacter.unramifiedTwist (σ := σ) (D := D) hϖ X
        z).scalarValue hn v (kpTransvectionPowerLift σ (simpleSwap_castSucc_ne_succ i).symm
          (((d⁻¹ : Fˣ) : F) * u) *
        kpTransvectionPowerLift σ (simpleSwap_castSucc_ne_succ i) ((d * t : Fˣ) : F))) μF ∧
    (absF (d : F) : ℂ) * kpCanonicalScalarFamily hϖ hn H c hA hσ μF hμF hex X h₂ z
        ((KPPrincipalSeriesCharacter.unramifiedTwist (σ := σ) (D := D) hϖ X z).scalarValue hn v)
        (g₁⁻¹ * kpTransvectionPowerLift σ (simpleSwap_castSucc_ne_succ i) ((d * t : Fˣ) : F)) =
      kpInverseTateFactor ϖ (kpUnramifiedRootCharacters hϖ X H c hA hσ z i.castSucc i.succ) *
        (ε.val (g₁ * g₂).left : ℂ)⁻¹ *
        ∫ u, (KPPrincipalSeriesCharacter.unramifiedTwist (σ := σ) (D := D) hϖ X z).scalarValue hn v
          (kpTransvectionPowerLift σ (simpleSwap_castSucc_ne_succ i).symm (((d⁻¹ : Fˣ) : F) * u) *
            kpTransvectionPowerLift σ (simpleSwap_castSucc_ne_succ i) ((d * t : Fˣ) : F)) ∂μF := by
  let _ : MeasurableSpace F := borel F
  have : μF.IsAddHaarMeasure := hμF
  have : BorelSpace F := ⟨rfl⟩
  obtain ⟨hint, hval⟩ := kpCanonicalScalarFamily_simpleSwap_eq_integral hμF hex X i h₂ z hz v
    (g₁⁻¹ * kpTransvectionPowerLift σ (simpleSwap_castSucc_ne_succ i) ((d * t : Fˣ) : F))
  set ψ : F → ℂ := fun u => (KPPrincipalSeriesCharacter.unramifiedTwist (σ := σ) (D := D) hϖ X
    z).scalarValue hn v (kpTransvectionPowerLift σ (simpleSwap_castSucc_ne_succ i).symm u *
      kpTransvectionPowerLift σ (simpleSwap_castSucc_ne_succ i) ((d * t : Fˣ) : F)) with hψdef
  have hpt : ∀ u, (KPPrincipalSeriesCharacter.unramifiedTwist (σ := σ) (D := D) hϖ X
      z).scalarValue hn v (g₂⁻¹ * kpTransvectionPowerLift σ (simpleSwap_castSucc_ne_succ i) u *
        (g₁⁻¹ * kpTransvectionPowerLift σ (simpleSwap_castSucc_ne_succ i) ((d * t : Fˣ) : F))) =
      (ε.val (g₁ * g₂).left : ℂ)⁻¹ * ψ u := fun u =>
    KPPrincipalSeriesCharacter.scalarValue_inv_mul_inv_mul hn _ v h₁ h₂ u _
  simp only [hpt] at hint hval
  have hε0 : (ε.val (g₁ * g₂).left : ℂ) ≠ 0 := Units.ne_zero _
  have hψ : Integrable ψ μF := by
    have h := hint.const_mul (ε.val (g₁ * g₂).left : ℂ)
    refine h.congr (Filter.Eventually.of_forall fun u => ?_)
    simp only
    rw [← mul_assoc, mul_inv_cancel₀ hε0, one_mul]
  have hd : ((d⁻¹ : Fˣ) : F) ≠ 0 := Units.ne_zero _
  refine ⟨integrable_comp_mul_left_residueAbs μF _ hd hψ, ?_⟩
  rw [hval, integral_const_mul, integral_comp_mul_left_residueAbs μF _ hd ψ]
  have habs : ((absF ((d⁻¹ : Fˣ) : F) : ℝ) : ℂ)⁻¹ = (absF (d : F) : ℂ) := by
    rw [Units.val_inv_eq_inv_val, map_inv₀]
    push_cast
    rw [inv_inv]
  rw [habs]
  ring

include hσ in
/-- The averaged dilated inner integrand at a point `u` with `1 + u t ≠ 0`: only the classes with
    `(1 + u t)⁻¹ ∈ Fˣⁿ` survive, where the torus element is central. -/
theorem sum_dilate_integrand_eq (hskew : ∀ a b, H b a = (H a b)⁻¹)
    (hrad : ∀ a, (∀ b, H a b = 1) ↔ ∃ v : Fˣ, v ^ n = a)
    (X : KPPrincipalSeriesCharacter σ D ε) (i : Fin s)
    (f : letI := D.topology; (X.principalSeries hn).obj)
    (fN : ℕ → (letI := D.topology; (X.principalSeries hn).obj)) (N₀ : ℕ)
    (hfN : ∀ N, N₀ ≤ N → ∀ (m : T̃) (y : F), X.scalarValue hn (fN N) ((m : σ.Extension) *
        kpTransvectionPowerLift σ (simpleSwap_castSucc_ne_succ i).symm y) =
      if 𝒱 y ≤ 𝒱 (ϖ : F) ^ N then X.scalarValue hn f m else 0)
    (R : Finset Fˣ) (hR : ∀ q : Fˣ ⧸ (powMonoidHom n : Fˣ →* Fˣ).range,
      ∃! ξ : Fˣ, ξ ∈ R ∧ (QuotientGroup.mk ξ : Fˣ ⧸ (powMonoidHom n : Fˣ →* Fˣ).range) = q)
    (M : ℕ) (Nd : Fˣ → ℕ) (hNd : ∀ d ∈ R, N₀ ≤ Nd d ∧ (M : ℤ) = Nd d + ord hϖ d) (hM : N₀ ≤ M)
    (z : Fin (s + 1) → ℂˣ) (t : Fˣ) (u : F) (hu : 1 + u * (t : F) ≠ 0) :
    ∑ d ∈ R, (KPPrincipalSeriesCharacter.unramifiedTwist (σ := σ) (D := D) hϖ X z).scalarValue hn
        (X.unramifiedSectionEquiv hϖ hn z (fN (Nd d)))
        (kpTransvectionPowerLift σ (simpleSwap_castSucc_ne_succ i).symm (((d⁻¹ : Fˣ) : F) * u) *
          kpTransvectionPowerLift σ (simpleSwap_castSucc_ne_succ i) ((d * t : Fˣ) : F)) =
      (R.card : ℂ) * X.scalarValue hn f 1 *
        (kpPowerClassWeight n (kpRootPowerCharacter σ H c n hA hσ
            (KPPrincipalSeriesCharacter.unramifiedTwist (σ := σ) (D := D) hϖ X z).centralCharacter
            i.castSucc i.succ) (1 + u * t) *
          (if 𝒱 (u / (1 + u * t)) ≤ 𝒱 (ϖ : F) ^ M then 1 else 0)) := by
  classical
  set p : Fˣ := Units.mk0 (1 + u * t) hu with hpdef
  have hp : (p : F) = 1 + u * t := rfl
  set Xz := KPPrincipalSeriesCharacter.unramifiedTwist (σ := σ) (D := D) hϖ X z with hXz
  have hterm : ∀ d ∈ R, Xz.scalarValue hn (X.unramifiedSectionEquiv hϖ hn z (fN (Nd d)))
      (kpTransvectionPowerLift σ (simpleSwap_castSucc_ne_succ i).symm (((d⁻¹ : Fˣ) : F) * u) *
        kpTransvectionPowerLift σ (simpleSwap_castSucc_ne_succ i) ((d * t : Fˣ) : F)) =
      (ε.val (H p⁻¹ d) : ℂ) * Xz.scalarValue hn (X.unramifiedSectionEquiv hϖ hn z (fN M))
        (((kpSimpleWeylTorus σ hn i t p : T̃) : σ.Extension) *
          kpTransvectionPowerLift σ (simpleSwap_castSucc_ne_succ i).symm (u / (p : F))) := by
    intro d hd
    rw [Xz.scalarValue_symm_mul_dilate hn H c hσ hskew _ i u t d p hp, mul_div_assoc,
      X.scalarValue_unramifiedSection_testVector_dilate hn hϖ f fN i N₀ hfN z _ (u / (p : F)) d
        (Nd d) M (hNd d hd).1 hM (hNd d hd).2]
  rw [Finset.sum_congr rfl hterm, ← Finset.sum_mul, sum_pairing_representatives H hA hrad ε R hR p⁻¹]
  have hone : Xz.scalarValue hn (X.unramifiedSectionEquiv hϖ hn z (fN M))
      (kpTransvectionPowerLift σ (simpleSwap_castSucc_ne_succ i).symm (u / (1 + u * t))) =
      if 𝒱 (u / (1 + u * t)) ≤ 𝒱 (ϖ : F) ^ M then X.scalarValue hn f 1 else 0 := by
    have h := X.scalarValue_unramifiedSection_testVector hn hϖ f (fN M) i M (hfN M hM) z 1
      (u / (1 + u * t))
    simp only [OneMemClass.coe_one, one_mul, map_one, kpUnramifiedIwasawaMultiplier_one hϖ,
      Units.val_one] at h
    rw [h]
  have key : ∀ w : Fˣ, (1 + u * (t : F)) * (w : F) ^ n = 1 → p⁻¹ = w ^ n := by
    intro w hw
    rw [← hp, ← Units.val_pow_eq_pow_val, ← Units.val_mul] at hw
    exact (eq_inv_of_mul_eq_one_right (Units.ext (by rw [hw, Units.val_one]))).symm
  by_cases hx : ∃ v : Fˣ, v ^ n = p⁻¹
  · obtain ⟨w₀, hw₀⟩ := hx
    have hcond : ∃ w : Fˣ, (1 + u * (t : F)) * (w : F) ^ n = 1 :=
      ⟨w₀, by rw [← hp, ← Units.val_pow_eq_pow_val, hw₀, ← Units.val_mul, mul_inv_cancel,
        Units.val_one]⟩
    rw [ite_eq_left ⟨w₀, hw₀⟩, Xz.scalarValue_kpSimpleWeylTorus_of_inv_eq_pow hn H c hA hσ _ i t p _
      (key _ hcond.choose_spec), hp, hone, kpPowerClassWeight, dite_eq_left hcond]
    split_ifs <;> ring
  · have hcond : ¬ ∃ w : Fˣ, (1 + u * (t : F)) * (w : F) ^ n = 1 :=
      fun ⟨w, hw⟩ => hx ⟨w, (key w hw).symm⟩
    rw [ite_eq_right hx, kpPowerClassWeight, dite_eq_right hcond]
    ring

include hσ in
/-- **Averaging.** Summing the dilated canonical maps over representatives `d` of `Fˣ / Fˣⁿ`, with
    test vectors of levels `N_d` such that `N_d + ord d = M`, gives the averaged integral over the
    classes `(1 + u t)⁻¹ ∈ Fˣⁿ` only. -/
theorem sum_kpCanonicalScalarFamily_dilate (hskew : ∀ a b, H b a = (H a b)⁻¹)
    (hrad : ∀ a, (∀ b, H a b = 1) ↔ ∃ v : Fˣ, v ^ n = a)
    (X : KPPrincipalSeriesCharacter σ D ε) (i : Fin s) {g₁ g₂ : σ.Extension}
    (h₁ : projection σ g₁ = permutation (s + 1) F (simpleSwap i))
    (h₂ : projection σ g₂ = permutation (s + 1) F (simpleSwap i))
    (f : letI := D.topology; (X.principalSeries hn).obj)
    (fN : ℕ → (letI := D.topology; (X.principalSeries hn).obj)) (N₀ : ℕ)
    (hfN : ∀ N, N₀ ≤ N → ∀ (m : T̃) (y : F), X.scalarValue hn (fN N) ((m : σ.Extension) *
        kpTransvectionPowerLift σ (simpleSwap_castSucc_ne_succ i).symm y) =
      if 𝒱 y ≤ 𝒱 (ϖ : F) ^ N then X.scalarValue hn f m else 0)
    (R : Finset Fˣ) (hR : ∀ q : Fˣ ⧸ (powMonoidHom n : Fˣ →* Fˣ).range,
      ∃! ξ : Fˣ, ξ ∈ R ∧ (QuotientGroup.mk ξ : Fˣ ⧸ (powMonoidHom n : Fˣ →* Fˣ).range) = q)
    (M : ℕ) (Nd : Fˣ → ℕ) (hNd : ∀ d ∈ R, N₀ ≤ Nd d ∧ (M : ℤ) = Nd d + ord hϖ d) (hM : N₀ ≤ M)
    (z : Fin (s + 1) → ℂˣ)
    (hz : z ∈ kpUnramifiedConvergenceChamber hϖ X H c hA hσ (simpleSwap i)) (t : Fˣ) :
    letI : MeasurableSpace F := borel F
    ∑ d ∈ R, (absF (d : F) : ℂ) * kpCanonicalScalarFamily hϖ hn H c hA hσ μF hμF hex X h₂ z
        ((KPPrincipalSeriesCharacter.unramifiedTwist (σ := σ) (D := D) hϖ X z).scalarValue hn
          (X.unramifiedSectionEquiv hϖ hn z (fN (Nd d))))
        (g₁⁻¹ * kpTransvectionPowerLift σ (simpleSwap_castSucc_ne_succ i) ((d * t : Fˣ) : F)) =
      kpInverseTateFactor ϖ (kpUnramifiedRootCharacters hϖ X H c hA hσ z i.castSucc i.succ) *
        (ε.val (g₁ * g₂).left : ℂ)⁻¹ * ((R.card : ℂ) * X.scalarValue hn f 1 *
          ∫ u, kpPowerClassWeight n (kpRootPowerCharacter σ H c n hA hσ
              (KPPrincipalSeriesCharacter.unramifiedTwist (σ := σ) (D := D) hϖ X z).centralCharacter
              i.castSucc i.succ) (1 + u * t) *
            (if 𝒱 (u / (1 + u * t)) ≤ 𝒱 (ϖ : F) ^ M then 1 else 0) ∂μF) := by
  let _ : MeasurableSpace F := borel F
  have : μF.IsAddHaarMeasure := hμF
  have : BorelSpace F := ⟨rfl⟩
  have hA' := fun d => kpCanonicalScalarFamily_dilate_eq_integral hμF hex X i h₁ h₂ z hz
    (X.unramifiedSectionEquiv hϖ hn z (fN (Nd d))) t d
  rw [Finset.sum_congr rfl (fun d _ => (hA' d).2), ← Finset.mul_sum,
    ← integral_finsetSum _ (fun d _ => (hA' d).1)]
  congr 1
  rw [← integral_const_mul]
  apply integral_congr_ae
  have hnull : μF {-((t : F)⁻¹)} = 0 := measure_singleton_eq_zero hϖ μF _
  have hae : ∀ᵐ u ∂μF, u ≠ -((t : F)⁻¹) := by
    rw [ae_iff]
    simpa using hnull
  filter_upwards [hae] with u hu
  have hut : 1 + u * (t : F) ≠ 0 := by
    intro h
    apply hu
    have ht : (t : F) ≠ 0 := t.ne_zero
    field_simp
    linear_combination h
  exact sum_dilate_integrand_eq hskew hrad X i f fN N₀ hfN R hR M Nd hNd hM z t u hut

end Averaging

end Langlands.KazhdanPatterson
