import Langlands.Covering.KazhdanPatterson.KPConstantTermBorelBandMoments
import Langlands.Global.AdelicGLBlockSiegelBounds
import Langlands.Global.LeftCosetExponentialBox

/-! # Height moments from decay on block Siegel representatives -/

noncomputable section

universe u w

open Filter MeasureTheory Topology Langlands.Global LeftCosetSpace Langlands.GeneralLinear NumberField
open AlgebraicGeometry Langlands.GroupScheme
open Langlands.Covering.CentralCover Langlands.Covering.GenuineAutomorphic
open PrimitiveAdelicHeight
open scoped ENNReal NNReal

namespace Langlands.KazhdanPatterson

section Decay

variable {K : Type u} [Field K] [NumberField K] {r : ℕ} {E : Type*}

/-- Exponential decay of a function on block Siegel representatives for every prescribed rate
when the sums of the diagonal logarithms in each block stay bounded. -/
def HasBlockSiegelExponentialDecay (p : E → AdelicGL K r) (P : BlockShape r) (f : E → ℂ) : Prop :=
  ∀ (L R : Set (AdelicGL K r)) (t B c : ℝ), IsCompact L → IsCompact R →
    L ⊆ (upperTriangularSubgroup r (Adeles K) : Set (AdelicGL K r)) →
    0 ≤ t → 0 ≤ B → 0 < c →
    ∃ C : ℝ, 0 ≤ C ∧ ∀ g, ∀ l ∈ L, ∀ k ∈ R, ∀ x : Fin r → ℝ,
      x ∈ blockSiegelChamber P t →
      (∀ i, |∑ j, x (P.index i j)| ≤ B) →
      p g = l * positiveDiagonal K r (Multiplicative.ofAdd x) * k →
      ‖f g‖ ≤ C * Real.exp (-c * ‖x‖)

end Decay

open NormalizedTwoCocycle.Extension (projection)

attribute [local instance] trivialCoefficientAction

set_option linter.style.haveILetI false

variable {K : Type u} [Field K] [NumberField K] {n : ℕ} [NeZero n] {r : ℕ} {A : Type w}
  [CommGroup A] [Finite A]
  (D : RestrictedProductCocycleData (adelicTameLinearLevel (kpNumberFieldIntegralRings (K := K))
    (kpNumberFieldTamePlaces (K := K) n) r) A)
  [∀ v, TopologicalSpace (D.localCocycle v).Extension]
  [∀ v, IsTopologicalGroup (D.localCocycle v).Extension]
  (hOpen : ∀ᶠ v in cofinite, IsOpen (D.liftedLevel v : Set (D.localCocycle v).Extension))
  (hπ : ∀ v, IsLocalHomeomorph (projection (D.localCocycle v)))
  (σ : RationalGL K r →* D.cocycle.Extension)
  (hσ : ∀ δ, kpNumberFieldAdelicProjection D (σ δ) = AdelicGL.rational K r δ)

local notation "E" => NormalizedTwoCocycle.Extension (RestrictedProductCocycleData.cocycle D)
local notation "p" => kpNumberFieldAdelicProjection D
local notation "hCover" => isFiniteCentralCovering_kpCoverProjection D hOpen hπ

private local instance kpLinearScheme_locallyOfFiniteType :
    LocallyOfFiniteType (kpLinearScheme K r).X.hom :=
  have := (isConnectedReductive_generalLinear K (Fin r)).smooth
  inferInstance

open scoped CategoryTheory.MonObj in
include hOpen hπ in
/-- The projection from the Kazhdan–Patterson cover to the adelic matrix group is proper. -/
theorem kpNumberFieldAdelicProjection_isProperMap :
    letI := D.adelicTopology
    IsProperMap p := by
  letI := D.adelicTopology
  haveI : IsTopologicalGroup E := D.adelic_isTopologicalGroup hOpen
  let e := GeneralLinearGroupPoints.adelicHomeomorph K r
  have he : (p : E → AdelicGL K r) = e ∘ kpCoverProjection D := by
    funext g
    change p g = e (kpCoverProjection D g)
    rw [kpCoverProjection_apply]
    exact (e.apply_symm_apply (p g)).symm
  rw [he]
  exact e.toHomeomorph.isProperMap.comp (hCover).isProperMap

include hOpen hπ hσ in
/-- Block Siegel decay and a block logarithmic height band on the support imply
finite moments of the nonnegative periodization on one rational fundamental domain. -/
theorem exists_kp_fundamentalDomain_height_moments_of_blockSiegel (P : BlockShape r)
    (f : E → ℂ) (B : ℝ) :
    letI := D.adelicTopology
    letI : MeasurableSpace E := borel _
    Continuous f →
    (∀ δ ∈ P.parabolic K, ∀ g, f (σ δ * g) = f g) →
    0 ≤ B → (∀ g, f g ≠ 0 → ∀ i, |blockLogHeight P (p g) i| ≤ B) →
    HasBlockSiegelExponentialDecay p P f →
    ∀ (μ : Measure E) [μ.IsHaarMeasure],
    ∃ F : Set E, IsFundamentalDomain σ.range F μ ∧ ∀ N : ℕ,
      (∫⁻ g in F, ENNReal.ofReal (AdelicMatrixHeight.height K r (p g) ^ N) *
        ∑' c : RationalParabolicCosets K P, ‖f (σ (Quotient.out c) * g)‖ₑ ∂μ) < ∞ := by
  letI := D.adelicTopology
  letI : MeasurableSpace E := borel _
  letI : BorelSpace E := ⟨rfl⟩
  haveI : IsTopologicalGroup E := D.adelic_isTopologicalGroup hOpen
  haveI : SecondCountableTopology E := (hCover).secondCountableTopology
  haveI : T2Space E := (hCover).t2Space
  intro hf hinv hB hsupp hdecay μ hμ
  rcases Nat.eq_zero_or_pos r with hr | hr
  · have hC : IsCompact (Set.univ : Set (AdelicGL K r)) := by
      rw [hr]
      haveI : Subsingleton (AdelicGL K 0) := ⟨fun _ _ => Units.ext (Subsingleton.elim _ _)⟩
      exact (Set.toFinite _).isCompact
    exact exists_kp_fundamentalDomain_height_moments_of_compact D hOpen hπ σ hσ P f hf hinv
      ⟨p ⁻¹' Set.univ, isCompact_preimage_kpNumberFieldAdelicProjection D hOpen hπ hC,
        fun _ _ => ⟨1, Subgroup.one_mem _, Set.mem_univ _⟩⟩ μ
  apply exists_kp_fundamentalDomain_height_moments D hOpen hπ σ hσ P f hf hinv μ
  intro N
  let Λ := (P.parabolic K).map σ
  have hΓ := kpRationalRange_isDiscrete D hOpen hπ σ hσ
  have hdisc : IsDiscrete (Λ : Set E) := hΓ.mono (Subgroup.map_le_range _ _)
  obtain ⟨L, R, t, hL, hR, hLt, ht, hred⟩ := exists_rational_parabolic_blockSiegel K P
  obtain ⟨c, hc, hbox⟩ := exists_lintegral_lt_top_of_exponentialBox Λ hdisc μ p
    (kpNumberFieldAdelicProjection_isProperMap D hOpen hπ)
    (kpNumberFieldAdelicProjection_surjective D) (positiveDiagonal K r) hL hR
  obtain ⟨C₀, hC₀, hheight⟩ := exists_height_mul_positiveDiagonal_le K hr hL hR
  let d : ℝ := Module.finrank ℚ K
  have hd : 0 < d := PositiveRealTorus.degree_pos K
  let c' := c + d * N
  have hc' : 0 < c' := add_pos_of_pos_of_nonneg hc (mul_nonneg hd.le (Nat.cast_nonneg _))
  obtain ⟨C₁, hC₁, htest⟩ := hdecay L R t (B / d) c' hL hR hLt ht
    (div_nonneg hB hd.le) hc'
  let a := kpPeriodizationHeight D
  let fN (q : LeftCosetSpace Λ) :=
    ENNReal.ofReal (orbitHeight σ.range a q.out ^ N) * ‖f q.out‖ₑ
  change (∫⁻ q, fN q ∂discreteQuotientMeasure Λ hdisc μ) < ∞
  apply hbox (C := ENNReal.ofReal (C₀ ^ N * C₁)) ENNReal.ofReal_lt_top
  intro q hq
  have hne : f q.out ≠ 0 := by
    intro he
    apply hq
    simp [fN, he]
  obtain ⟨δ, l, k, x, hl, hk, hx, hrep, hsum⟩ := hred (p q.out)
  let e := σ δ.val * q.out
  let δΛ : Λ := ⟨σ δ.val, ⟨δ.val, δ.property, rfl⟩⟩
  have he : p e = l * positiveDiagonal K r (Multiplicative.ofAdd x) * k := by
    rw [show e = σ δ.val * q.out from rfl, map_mul, hσ, hrep]
  refine ⟨e, l, k, x, (mk_subgroup_mul Λ δΛ q.out).trans (mk_out Λ q), hl, hk, he, ?_⟩
  have hs (i : Fin P.length) : |∑ j, x (P.index i j)| ≤ B / d := by
    have h := hsupp q.out hne i
    change |∑ j, iwasawaLog K r (p q.out) (P.index i j)| ≤ B at h
    rw [← hsum i, abs_mul, abs_of_pos hd] at h
    exact (le_div_iff₀ hd).mpr (by simpa only [mul_comm] using h)
  have hfE : ‖f e‖ ≤ C₁ * Real.exp (-c' * ‖x‖) := htest e l hl k hk x hx hs he
  have horbit : orbitHeight σ.range a q.out ≤ a e := by
    let δΓ : σ.range := ⟨σ δ.val, ⟨δ.val, rfl⟩⟩
    rw [← orbitHeight_mul_left σ.range a δΓ q.out]
    exact orbitHeight_le σ.range (fun _ => le_max_left _ _) _
  have hEh : a e ≤ C₀ * Real.exp (d * ‖x‖) := by
    change kpPeriodizationHeight D e ≤ _
    rw [kpPeriodizationHeight_eq D hr, he]
    exact hheight l hl k hk x
  have hNN (g : E) : 1 ≤ a g := le_max_left _ _
  have hpow := pow_le_pow_left₀ (zero_le_one.trans (one_le_orbitHeight σ.range hNN q.out))
    (horbit.trans hEh) N
  have hfEq : f e = f q.out := hinv δ.val δ.property q.out
  have hn : 0 ≤ (C₀ * Real.exp (d * ‖x‖)) ^ N :=
    pow_nonneg (mul_nonneg (zero_le_one.trans hC₀) (Real.exp_nonneg _)) _
  calc
    fN q ≤ ENNReal.ofReal ((C₀ * Real.exp (d * ‖x‖)) ^ N) *
        ENNReal.ofReal (C₁ * Real.exp (-c' * ‖x‖)) := by
      rw [show fN q = ENNReal.ofReal (orbitHeight σ.range a q.out ^ N) * ‖f q.out‖ₑ from rfl,
        ← hfEq, ← ofReal_norm]
      exact mul_le_mul' (ENNReal.ofReal_le_ofReal hpow) (ENNReal.ofReal_le_ofReal hfE)
    _ = ENNReal.ofReal (C₀ ^ N * C₁) * ENNReal.ofReal (Real.exp (-c * ‖x‖)) := by
      rw [← ENNReal.ofReal_mul hn,
        ← ENNReal.ofReal_mul (mul_nonneg (pow_nonneg (zero_le_one.trans hC₀) _) hC₁)]
      congr 1
      rw [mul_pow, ← Real.exp_nat_mul]
      calc
        _ = (C₀ ^ N * C₁) * (Real.exp (N * (d * ‖x‖)) * Real.exp (-c' * ‖x‖)) := by ring
        _ = _ := by
          rw [← Real.exp_add]
          congr 2
          dsimp [c']
          ring

end Langlands.KazhdanPatterson
