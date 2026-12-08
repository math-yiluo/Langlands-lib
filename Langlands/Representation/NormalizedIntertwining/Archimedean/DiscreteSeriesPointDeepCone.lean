import Langlands.Representation.NormalizedIntertwining.Archimedean.BlockUniformGrowth
import Langlands.Representation.NormalizedIntertwining.Archimedean.IntertwiningMajorantIntegrabilityProof
import Langlands.Representation.NormalizedIntertwining.Archimedean.DiscreteSeriesPointCompactLevi
import Langlands.Representation.NormalizedIntertwining.Archimedean.PrincipalSeriesCompactPicture
import Langlands.Representation.NormalizedIntertwining.Archimedean.AdjacentPresentation
import Langlands.Representation.NormalizedIntertwining.Archimedean.ExchangeIdentity

/-!
# Absolute convergence in a deep inversion region

Uniform block growth bounds and compact finiteness give a common growth
exponent for the inducing vectors. The integrability of majorants then
gives absolute convergence for sufficiently large real differences on
the inversions.
-/

noncomputable section

open scoped Matrix Matrix.Norms.Operator NNReal

namespace Langlands.NormalizedIntertwining.Archimedean

open Langlands.GeneralLinear Langlands.Archimedean Langlands.HarmonicAnalysis
open LeviTensor MeasureTheory

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {F : Type} [RCLike F] {N : ℕ} (B : BlockShape N) {π : Blocks F B}

private theorem blockHeight_le (m : B.Levi F) (i : Fin B.length) :
    unitHeight (m i) ≤ (B.size i : ℝ) * unitHeight (B.leviEmbedding F m) := by
  have h (x : B.Levi F) : ‖(x i).val‖ ≤ (B.size i : ℝ) * ‖(B.leviEmbedding F x).val‖ := by
    refine HeightBound.norm_le_of_apply_le (norm_nonneg _) fun a b => ?_
    rw [← B.leviEmbedding_apply_same]
    exact HeightBound.norm_apply_le_norm _ _ _
  have hsize : 1 ≤ (B.size i : ℝ) := by exact_mod_cast B.positive i
  have hsz : 0 ≤ (B.size i : ℝ) := by positivity
  have hH := one_le_unitHeight (B.leviEmbedding F m)
  have hval : ‖(m i).val‖ ≤ (B.size i : ℝ) * unitHeight (B.leviEmbedding F m) :=
    (h m).trans (mul_le_mul_of_nonneg_left (norm_val_le_unitHeight _) hsz)
  have hInv : ‖((m i)⁻¹).val‖ ≤ (B.size i : ℝ) * unitHeight (B.leviEmbedding F m) := by
    have h' := h m⁻¹
    rw [map_inv] at h'
    exact h'.trans (mul_le_mul_of_nonneg_left (norm_inv_le_unitHeight _) hsz)
  exact max_le (by nlinarith [mul_nonneg (sub_nonneg.mpr hsize) (sub_nonneg.mpr hH)])
    (max_le hval hInv)

private theorem leviSpan_growth (r : Fin B.length → ℕ)
    (hπ : ∀ i g, g ∈ (π i).KFinite →
      ∃ C : ℝ, 0 ≤ C ∧ ∀ x, ‖g x‖ ≤ C * unitHeight x ^ r i)
    {φ : B.Levi F → ℂ} (hφ : φ ∈ leviSpan (fun i => (π i).KFinite)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ m, ‖φ m‖ ≤ C * unitHeight (B.leviEmbedding F m) ^ (∑ i, r i) := by
  refine leviSpan_induction (p := fun φ => ∃ C : ℝ, 0 ≤ C ∧
    ∀ m, ‖φ m‖ ≤ C * unitHeight (B.leviEmbedding F m) ^ (∑ i, r i))
    (fun g hg => ?_) ?_ ?_ ?_ hφ
  · choose C hC h using fun i => hπ i (g i) (hg i)
    refine ⟨∏ i, (C i * (B.size i : ℝ) ^ r i), Finset.prod_nonneg fun i _ =>
      mul_nonneg (hC i) (pow_nonneg (by positivity) _), fun m => ?_⟩
    simp only [prodFun, norm_prod]
    calc
      _ ≤ ∏ i, C i * ((B.size i : ℝ) * unitHeight (B.leviEmbedding F m)) ^ r i := by
        refine Finset.prod_le_prod₀ (fun i _ => norm_nonneg _) fun i _ => (h i (m i)).trans ?_
        exact mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (zero_le_one.trans (one_le_unitHeight _)) (blockHeight_le B m i) _) (hC i)
      _ = _ := by
        simp only [mul_pow, ← mul_assoc, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
  · exact ⟨0, le_rfl, fun m => by simp⟩
  · intro f g ⟨C, hC, hf⟩ ⟨D, hD, hg⟩
    refine ⟨C + D, add_nonneg hC hD, fun m => ?_⟩
    exact (norm_add_le (f m) (g m)).trans (by rw [add_mul]; exact add_le_add (hf m) (hg m))
  · intro a f ⟨C, hC, hf⟩
    refine ⟨‖a‖ * C, mul_nonneg (norm_nonneg _) hC, fun m => ?_⟩
    rw [Pi.smul_apply, norm_smul, mul_assoc]
    exact mul_le_mul_of_nonneg_left (hf m) (norm_nonneg _)

set_option maxHeartbeats 4100000 in
private theorem compact_slices_growth (r : Fin B.length → ℕ)
    (hπ : ∀ i g, g ∈ (π i).KFinite →
      ∃ C : ℝ, 0 ≤ C ∧ ∀ x, ‖g x‖ ≤ C * unitHeight x ^ r i)
    (s : Fin B.length → ℂ) (f : inducedKFinite π s) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (k : unitaryCompact F N) (m : B.Levi F),
      ‖slice B s f.val k.val m‖ ≤ C * unitHeight (B.leviEmbedding F m) ^ (∑ i, r i) := by
  classical
  let W₀ := Submodule.span ℂ (Set.range fun k : unitaryCompact F N =>
    Whittaker.rightTranslation ℂ (GeneralLinear N F) k.val f.val)
  let W := W₀.map (sliceLinear (B := B) s 1)
  have : FiniteDimensional ℂ W₀ := f.property.2
  have : FiniteDimensional ℂ W := Module.Finite.map W₀ (sliceLinear (B := B) s 1)
  have hW : W ≤ leviSpan (fun i => (π i).KFinite) := by
    refine Submodule.map_le_iff_le_comap.mpr (Submodule.span_le.mpr ?_)
    rintro _ ⟨k, rfl⟩
    change slice B s (Whittaker.rightTranslation ℂ (GeneralLinear N F) k.val f.val) 1 ∈
      leviSpan (fun i => (π i).KFinite)
    rw [PrincipalSeries.slice_rightTranslation_one]
    exact (kFiniteLeviProduct_eq_leviSpan π).le (slice_mem_kFiniteLeviProduct f k)
  have hs (k : unitaryCompact F N) : slice B s f.val k.val ∈ W :=
    ⟨_, Submodule.subset_span ⟨k, rfl⟩, PrincipalSeries.slice_rightTranslation_one s f.val k.val⟩
  obtain ⟨T, hT⟩ := exists_finset_eval_injective W
  let ev : W →ₗ[ℂ] (T → ℂ) :=
    LinearMap.pi fun j => (LinearMap.proj j.val).comp W.subtype
  have hev : Function.Injective ev := by
    apply LinearMap.ker_eq_bot.mp
    rw [LinearMap.ker_eq_bot']
    intro g hg
    apply Subtype.ext
    exact hT g.val g.property fun m hm => congrFun hg ⟨m, hm⟩
  obtain ⟨L, hL⟩ := LinearMap.exists_leftInverse_of_injective ev (LinearMap.ker_eq_bot.mpr hev)
  let b (j : T) := L (Pi.single j (1 : ℂ))
  choose C hC hc using fun j => leviSpan_growth B r hπ (hW (b j).property)
  have hBound (j : T) : ∃ D : ℝ, 0 ≤ D ∧ ∀ k : unitaryCompact F N, ‖slice B s f.val k.val j.val‖ ≤ D := by
    have hcont : Continuous fun k : GeneralLinear N F => slice B s f.val k j.val :=
      continuous_const.mul (f.property.1.1.continuous.comp (continuous_const.mul continuous_id))
    obtain ⟨D, hD⟩ := (isCompact_unitaryCompact_set F N).exists_bound_of_continuousOn hcont.continuousOn
    exact ⟨max D 0, le_max_right _ _, fun k => (hD k.val k.property).trans (le_max_left _ _)⟩
  choose D hD hd using hBound
  refine ⟨∑ j, D j * C j, Finset.sum_nonneg fun j _ => mul_nonneg (hD j) (hC j), fun k m => ?_⟩
  let φ : W := ⟨slice B s f.val k.val, hs k⟩
  have hb : (∑ j : T, ev φ j • Pi.single j (1 : ℂ)) = ev φ := by
    funext j
    simp [Pi.single_apply, smul_eq_mul]
  have hφ : ∑ j : T, ev φ j • b j = φ := by
    calc
      _ = L (∑ j : T, ev φ j • Pi.single j (1 : ℂ)) := by simp only [map_sum, map_smul, b]
      _ = L (ev φ) := congrArg L hb
      _ = φ := LinearMap.congr_fun hL φ
  have hm := congrArg (fun u : W => u.val m) hφ
  change ‖φ.val m‖ ≤ _
  rw [← hm]
  simp only [Submodule.coe_sum, Finset.sum_apply, Submodule.coe_smul, Pi.smul_apply]
  calc
    _ ≤ ∑ j : T, ‖ev φ j • (b j).val m‖ := norm_sum_le _ _
    _ ≤ ∑ j : T, (D j * C j) * unitHeight (B.leviEmbedding F m) ^ (∑ i, r i) := by
      refine Finset.sum_le_sum fun j _ => ?_
      rw [norm_smul, mul_assoc]
      exact mul_le_mul (hd j k) (hc j m) (norm_nonneg _) (hD j)
    _ = _ := by rw [Finset.sum_mul]

private theorem norm_inducingCharacter_eq (s : Fin B.length → ℂ) (m : B.Levi F) :
    ‖inducingCharacter B s m‖ =
      ∏ i, ((normalizedDeterminantAbs F (B.size i) (m i) : ℝ≥0ˣ) : ℝ) ^
        ((s i).re + blockHalfExponent B.size i) := by
  simp only [inducingCharacter, norm_prod]
  refine Finset.prod_congr rfl fun i _ => ?_
  have hp : 0 < ((normalizedDeterminantAbs F (B.size i) (m i) : ℝ≥0ˣ) : ℝ) :=
    NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr (Units.ne_zero _))
  rw [Complex.norm_cpow_eq_rpow_re_of_pos hp, Complex.add_re, Complex.ofReal_re]

variable [MeasurableSpace F] [BorelSpace F]

/-- Every family of irreducible admissible inducing blocks has a common
lower bound on inversion differences ensuring absolute convergence of the
unnormalized integral on all compact-finite vectors. -/
def InducedDeepConeIntegrabilityFor (F : Type) [RCLike F] [MeasurableSpace F] [BorelSpace F] : Prop :=
  ∀ (μ : AdditiveHaarMeasure F) (N : ℕ) (B : BlockShape N) (π : Blocks F B),
    (∀ i, (π i).IsIrreducibleAdmissible) →
    ∀ σ : Equiv.Perm (Fin B.length), ∃ c : ℝ, ∀ s : Fin B.length → ℂ,
      (∀ ij ∈ permutationInversions B.length σ, c < (s ij.1 - s ij.2).re) →
      ∀ (f : inducedKFinite π s) (g : GeneralLinear N F),
        Integrable (fun x : InversionCoordinates B σ → F =>
          f.val ((weylRepresentative F B σ)⁻¹ * inversionRadical F B σ x * g))
          (Measure.pi fun _ => μ.measure)

set_option maxHeartbeats 4200000 in
theorem inducedDeepConeIntegrabilityFor_of_majorant (hMajorant : IntertwiningMajorantIntegrabilityFor F) :
    InducedDeepConeIntegrabilityFor F := by
  intro μ N B π hπ σ
  choose r hr using fun i => BlockUniformGrowth.exists_uniform_hasWordGrowth (π i) (hπ i)
  have hBlock (i : Fin B.length) (f : GeneralLinear (B.size i) F → ℂ) (hf : f ∈ (π i).KFinite) :
      ∃ C : ℝ, 0 ≤ C ∧ ∀ g, ‖f g‖ ≤ C * unitHeight g ^ r i :=
    hr i f hf []
  obtain ⟨c, hc⟩ := hMajorant μ N B σ ((∑ i, r i : ℕ) : ℝ)
  refine ⟨c, fun s hs f g => ?_⟩
  obtain ⟨C, hC, hBound⟩ := compact_slices_growth B r hBlock s f
  let Φ (g : GeneralLinear N F) := (C + 1)⁻¹ * ‖f.val g‖
  have hPos : 0 < C + 1 := by linarith
  have hcont : Continuous Φ := continuous_const.mul f.property.1.1.continuous.norm
  have hBound' (m : B.Levi F) (u : GeneralLinear N F) (hu : u ∈ B.unipotentSubgroup F)
      (k : GeneralLinear N F) (hk : k ∈ unitaryCompact F N) :
      |Φ (B.leviEmbedding F m * u * k)| ≤
        (∏ i, ((normalizedDeterminantAbs F (B.size i) (m i) : ℝ≥0ˣ) : ℝ) ^
          ((s i).re + blockHalfExponent B.size i)) *
          unitHeight (B.leviEmbedding F m) ^ ((∑ i, r i : ℕ) : ℝ) := by
    obtain ⟨u, hu, rfl⟩ := hu
    let p : B.parabolic F := B.leviInParabolic F m * u
    have hp : B.leviProjection F p = m := by
      rw [map_mul, show B.leviProjection F u = 1 from hu, mul_one]
      exact B.leviProjection_section F m
    have he := apply_parabolic_mul_unitary f p ⟨k, hk⟩
    rw [hp] at he
    change f.val (B.leviEmbedding F m * u.val * k) =
      inducingCharacter B s m * slice B s f.val k m at he
    change |Φ (B.leviEmbedding F m * u.val * k)| ≤ _
    rw [show |Φ (B.leviEmbedding F m * u.val * k)| =
      (C + 1)⁻¹ * ‖f.val (B.leviEmbedding F m * u.val * k)‖ from
      abs_of_nonneg (mul_nonneg (inv_nonneg.mpr hPos.le) (norm_nonneg _)), he, norm_mul,
      mul_left_comm (C + 1)⁻¹ ‖inducingCharacter B s m‖, norm_inducingCharacter_eq B s m, Real.rpow_natCast]
    refine mul_le_mul_of_nonneg_left ?_ (Finset.prod_nonneg fun i _ => Real.rpow_nonneg (by positivity) _)
    rw [inv_mul_le_iff₀ hPos]
    exact (hBound ⟨k, hk⟩ m).trans (mul_le_mul_of_nonneg_right (by linarith)
      (pow_nonneg (zero_le_one.trans (one_le_unitHeight _)) _))
  have hi := hc (fun i => (s i).re) (fun ij hij => by simpa only [Complex.sub_re] using hs ij hij)
    Φ hcont hBound' g
  have hNorm : Integrable (fun x : InversionCoordinates B σ → F =>
      ‖f.val ((weylRepresentative F B σ)⁻¹ * inversionRadical F B σ x * g)‖)
      (Measure.pi fun _ => μ.measure) := (hi.const_mul (C + 1)).congr
    (Filter.Eventually.of_forall fun x => mul_inv_cancel_left₀ hPos.ne' _)
  have hMeas : AEStronglyMeasurable (fun x : InversionCoordinates B σ → F =>
      f.val ((weylRepresentative F B σ)⁻¹ * inversionRadical F B σ x * g))
      (Measure.pi fun _ => μ.measure) :=
    (f.property.1.1.continuous.comp
      ((continuous_const.mul (continuous_inversionRadical (F := F) B σ)).mul continuous_const)).aestronglyMeasurable
  exact hNorm.mono' hMeas (Filter.Eventually.of_forall fun _ => le_rfl)

/-- Deep convergence of unnormalized integrals over \(\mathbb R\) and \(\mathbb C\). -/
def InducedDeepConeIntegrabilityStatement : Prop :=
  InducedDeepConeIntegrabilityFor ℝ ∧ InducedDeepConeIntegrabilityFor ℂ

theorem inducedDeepConeIntegrability : InducedDeepConeIntegrabilityStatement :=
  ⟨inducedDeepConeIntegrabilityFor_of_majorant intertwiningMajorantIntegrability.1,
    inducedDeepConeIntegrabilityFor_of_majorant intertwiningMajorantIntegrability.2⟩

end Langlands.NormalizedIntertwining.Archimedean
