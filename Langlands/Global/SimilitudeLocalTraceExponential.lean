import Langlands.Global.SimilitudeLocalExponentialProduct
import Langlands.Global.SimilitudeTraceHaarNormalization

/-! # Trace-normalized local similitude exponential charts -/

noncomputable section

open MeasureTheory MeasureTheory.Measure Metric Module NumberField Set
open Langlands.Global Langlands.Global.RationalLattice
open Langlands.HarmonicAnalysis.UnitConjugation
open scoped ENNReal NNReal Pointwise TensorProduct

set_option autoImplicit false

namespace Langlands.Shimura.AlgebraInvolution

section Chart

variable {F A : Type*} [NontriviallyNormedField F] [NormedRing A] [NormedAlgebra F A]
  [IsUltrametricDist A] (σ : AlgebraInvolution F A) {r : ℝ} (hr : 0 < r) (hr₁ : r < 1)
  [MeasurableSpace σ.similitudeLieAlgebra] [MeasurableSpace σ.similitudes]

/-- The exponential chart transports the additive measure to the restriction of group Haar. -/
def IsSimilitudeExponentialHaarChart
    (e : closedBall (0 : σ.similitudeLieAlgebra) r ≃ₜ σ.normSimilitudeCongruence hr.le hr₁)
    (μ : Measure σ.similitudeLieAlgebra) (μG : Measure σ.similitudes) : Prop :=
  (∀ x, (σ.underlyingUnit (e x).val : A) = NormedSpace.exp ((x.val : σ.similitudeLieAlgebra) : A)) ∧
    μG.comap (σ.normSimilitudeCongruence hr.le hr₁).subtype = σ.similitudeHaarInChart e μ

end Chart

section FinitePlace

variable {B : Type} [Ring B] [Nontrivial B] [Algebra ℚ B] [Module.Finite ℚ B] [IsSimpleRing B]
  (σ : AlgebraInvolution ℚ B) (v : Global.FinitePlace ℚ)

local notation "K" => FiniteCompletion ℚ v
local notation "A" => K ⊗[ℚ] B
local notation "L" => AlgebraInvolution.similitudeLieAlgebra (AlgebraInvolution.baseChange σ K)
local notation "G" => AlgebraInvolution.similitudes (AlgebraInvolution.baseChange σ K)

private local instance : TopologicalSpace A := moduleTopology K A
private local instance : MeasurableSpace L := borel L
private local instance : BorelSpace L := ⟨rfl⟩
private local instance : MeasurableSpace G := borel G
private local instance : BorelSpace G := ⟨rfl⟩

set_option maxHeartbeats 600000 in
/-- For sufficiently small radii, the trace-normalized group measure in the
exponential chart agrees with the trace-normalized additive measure. -/
theorem exists_localTraceExponentialHaar (b : Basis (Fin (finrank K A)) K A)
    (Λ : Subring B) (hfg : Λ.toAddSubgroup.FG) (hspan : Submodule.span ℚ (Λ : Set B) = ⊤) :
    let : Algebra ℚ K := inferInstance
    let : Algebra K A := inferInstance
    let : NontriviallyNormedField K := completionNormedField v
    let : NormedRing A := leftRegularNormedRing b
    let : NormedAlgebra K A := leftRegularNormedAlgebra b
    let : IsUltrametricDist A := leftRegularNormedRing_ultrametric b
    ∃ ε > (0 : ℝ), ∀ (r : ℝ) (hr : 0 < r) (hr₁ : r < 1), r ≤ ε →
      ∃ e : closedBall (0 : L) r ≃ₜ (σ.baseChange K).normSimilitudeCongruence hr.le hr₁,
        (σ.baseChange K).IsSimilitudeExponentialHaarChart hr hr₁ e
          (σ.localLieTraceHaar v) (σ.localSimilitudeTraceHaar v) := by
  classical
  let : Algebra ℚ K := inferInstance
  let : Algebra K A := inferInstance
  let : NontriviallyNormedField K := completionNormedField v
  let : CharZero K := Algebra.charZero_of_charZero ℚ K
  let : LocallyCompactSpace K := AdelicSpaceLevelTopologyProof.finiteCompletion_locallyCompactSpace ℚ v
  let : ProperSpace K := ProperSpace.of_nontriviallyNormedField_of_weaklyLocallyCompactSpace K
  let : NormedRing A := leftRegularNormedRing b
  let : NormedAlgebra K A := leftRegularNormedAlgebra b
  let : IsUltrametricDist A := leftRegularNormedRing_ultrametric b
  let τ := σ.baseChange K
  let μ := σ.localLieTraceHaar v
  let μG := σ.localSimilitudeTraceHaar v
  let : μ.IsAddHaarMeasure := (σ.localLieTraceHaar_spec v).1
  let : μG.IsHaarMeasure := (σ.localSimilitudeTraceHaar_spec v).1
  obtain ⟨ε, hε, hchart⟩ := τ.exists_localSimilitudeExponentialHaar μ μG
  obtain ⟨bΛ, hbΛ⟩ := exists_order_basis_span Λ hfg hspan
  let Λv := localCompletedOrder Λ v
  have hΛ (x : A) : x ∈ Λv ↔ ∀ i, ‖(bΛ.baseChange K).repr x i‖ ≤ 1 := by
    rw [mem_localCompletedOrder hbΛ v x]
    simp only [IsDedekindDomain.HeightOneSpectrum.mem_adicCompletionIntegers,
      Valued.toNormedField.norm_le_one_iff]
  have hΛcompact : IsCompact (Λv : Set A) := by
    have heq : (Λv : Set A) = localCoordinateLattice v (bΛ.baseChange K) := by
      ext x
      exact mem_localCompletedOrder hbΛ v x
    rw [heq]
    exact (isCompact_isOpen_localCoordinateLattice v (bΛ.baseChange K)).1
  obtain ⟨C, hC⟩ := hΛcompact.isBounded.exists_norm_le
  obtain ⟨_, _, horder⟩ := τ.exists_localOrderExponentialVolume (I := Fin _) μ μG
  obtain ⟨δ, hδ, hδchart⟩ := horder Λv (bΛ.baseChange K) hΛ
  obtain ⟨M, hM, hMvol⟩ := (σ.localSimilitudeTraceHaar_spec v).2.2 Λ hfg hspan
  let p := Rat.HeightOneSpectrum.natGenerator v
  have hp : Nat.Prime p := Rat.HeightOneSpectrum.prime_natGenerator v
  have hpv : (p : 𝓞 ℚ) ∈ v.asIdeal := by
    apply (Ideal.apply_mem_of_equiv_iff (f := Rat.IsIntegralClosure.intEquiv (𝓞 ℚ))).mp
    rw [map_natCast]
    exact (Rat.HeightOneSpectrum.natGenerator_dvd_iff v).mp (dvd_refl p)
  have hpnorm : ‖(p : K)‖ < 1 := norm_natCast_adicCompletion_lt_one v hpv
  refine ⟨ε, hε, fun r hr hr₁ hre => ?_⟩
  obtain ⟨e, he, c, _, hc⟩ := hchart r hr hr₁ hre
  have hCpos : 0 < max C 1 := zero_lt_one.trans_le (le_max_right _ _)
  obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one (lt_min hδ (div_pos hr hCpos)) hpnorm
  let N := M * p ^ k
  have hN : N ≠ 0 := (mul_pos hM (pow_pos hp.pos _)).ne'
  have hNnorm : ‖(N : K)‖ ≤ ‖(p : K)‖ ^ k := by
    rw [show N = M * p ^ k from rfl, Nat.cast_mul, Nat.cast_pow, norm_mul, norm_pow]
    exact mul_le_of_le_one_left (pow_nonneg (norm_nonneg _) _)
      (IsUltrametricDist.norm_natCast_le_one K M)
  obtain ⟨eΛ, heΛ, _⟩ := hδchart (N : K) (Nat.cast_ne_zero.mpr hN)
    (hNnorm.trans_lt (hk.trans_le (min_le_left _ _)))
  let U := τ.localOrderLieLattice Λv (N : K)
  have hUD : U ⊆ closedBall (0 : L) r := by
    intro x hx
    change (x : A) ∈ (N : K) • (Λv : Set A) at hx
    obtain ⟨y, hy, hxy⟩ := hx
    rw [mem_closedBall, dist_zero_right]
    change ‖(x : A)‖ ≤ r
    rw [← hxy, norm_smul]
    calc
      _ ≤ ‖(N : K)‖ * max C 1 := mul_le_mul_of_nonneg_left
        ((hC y hy).trans (le_max_left _ _)) (norm_nonneg _)
      _ ≤ r := (le_div_iff₀ hCpos).mp
        (hNnorm.trans (hk.le.trans (min_le_right _ _)))
  have hUzero : (0 : L) ∈ U := ⟨0, Λv.zero_mem, smul_zero _⟩
  let LZ := σ.congruenceLieLatticeInLie Λ N
  let : Submodule.IsLattice ℚ LZ := σ.congruenceLieLatticeInLie_isLattice Λ hfg hspan hN
  let bZ := finBasis ℤ LZ
  let : TopologicalSpace (K ⊗[ℚ] σ.lieAlgebra) := moduleTopology K _
  let f := σ.localLieBaseChangeEquiv v
  have hpre : f ⁻¹' U = localCoordinateLattice v ((bZ.extendOfIsLattice ℚ).baseChange K) :=
    σ.preimage_localOrderLieLattice_eq v Λ hfg hspan hN bZ
  have him : f '' (f ⁻¹' U) = U := image_preimage_eq _ f.surjective
  obtain ⟨hcompact, hopen⟩ :=
    isCompact_isOpen_localCoordinateLattice v ((bZ.extendOfIsLattice ℚ).baseChange K)
  have hUcompact : IsCompact U := him ▸ (hpre.symm ▸ hcompact).image f.continuous
  have hUopen : IsOpen U := him ▸ f.isOpenMap _ (hpre.symm ▸ hopen)
  have hMatch (x : U) : (e ⟨x.val, hUD x.property⟩).val = (eΛ x).val := by
    apply τ.underlyingUnit_injective (algebraMap K A).injective
    apply Units.ext
    exact (he _).trans (heΛ x).symm
  have hIm : τ.similitudeLieChartImage hr hr₁ e U = τ.localOrderCongruencePoints Λv (N : K) := by
    ext g
    constructor
    · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
      rw [hMatch ⟨x.val, hx⟩]
      exact (eΛ ⟨x.val, hx⟩).property
    · intro hg
      obtain ⟨x, hx⟩ := eΛ.surjective ⟨g, hg⟩
      exact ⟨e ⟨x.val, hUD x.property⟩, ⟨_, x.property, rfl⟩,
        (hMatch x).trans (congrArg Subtype.val hx)⟩
  have hmass : μG (τ.localOrderCongruencePoints Λv (N : K)) = μ U := by
    change μG (τ.orderCongruenceSubgroup Λv N) = μ (τ.orderLieAddSubgroup Λv (N : K))
    have h := hMvol N hN (dvd_mul_right M (p ^ k))
    rw [ENNReal.coe_one, one_mul] at h
    exact h
  have hvol := τ.measure_similitudeLieChartImage hr hr₁ e μ μG c hc hUopen.measurableSet hUD
  rw [hIm, hmass] at hvol
  have hc' : (c : ℝ≥0∞) = 1 :=
    (ENNReal.mul_left_inj (hUopen.measure_ne_zero _ ⟨0, hUzero⟩)
      hUcompact.measure_lt_top.ne).mp (hvol.symm.trans (one_mul (μ U)).symm)
  have hc₁ : c = 1 := ENNReal.coe_injective (hc'.trans ENNReal.coe_one.symm)
  exact ⟨e, he, by simpa only [hc₁, one_smul] using hc⟩

end FinitePlace

end Langlands.Shimura.AlgebraInvolution
