import Langlands.Analysis.CompactLeftKernelL2
import Langlands.HarmonicAnalysis.Distribution.RenardHeckeCompactHaar
import Langlands.Representation.Archimedean.CompactRepresentativeDensity
import Langlands.Representation.Archimedean.CoverCompactDerivativeInversion
import Langlands.Representation.Archimedean.CoverCompactProductHaar
import Langlands.Representation.Archimedean.CurveDerivativeParametrix

/-! # A compact left-derivative parametrix in Haar square norm -/

set_option autoImplicit false

noncomputable section

open Filter Function MeasureTheory Metric Multiplicative Set
open scoped ENNReal

namespace Langlands.RealReductive

open Langlands.Analysis Langlands.Archimedean
open Langlands.HarmonicAnalysis.Distribution.RenardHecke
open OneParameterParametrix

-- Use scalar restriction on the complex Banach space, as in the orbit parametrix.
attribute [local instance 1100] Module.complexToReal NormedSpace.complexToReal

private theorem toLp_comp_compactLeftKernel
    {K : Type*} [Group K] [TopologicalSpace K] [IsTopologicalGroup K]
    [T2Space K] [CompactSpace K] [SecondCountableTopology K] [MeasurableSpace K] [BorelSpace K]
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [CompleteSpace V]
    (μ : Measure K) [μ.IsHaarMeasure] [μ.InnerRegularCompactLTTop]
    {T : Type*} [TopologicalSpace T] [SecondCountableTopology T] [MeasurableSpace T] [BorelSpace T]
    (ν : Measure T) [IsFiniteMeasure ν] {a : T → K} (ha : Continuous a)
    {ψ : T → ℂ} (hψ : Continuous ψ) {M : ℝ} (hM : ∀ᵐ t ∂ν, ‖ψ t‖ ≤ M)
    (S : Lp V 2 μ →L[ℂ] C(K, V))
    (hS : ∀ u : C(K, V), S (ContinuousMap.toLp (E := V) 2 μ ℂ u) =
      ∫ t, ψ t • compactLeftTranslate (a t)⁻¹ u ∂ν) (v : Lp V 2 μ) :
    ContinuousMap.toLp (E := V) 2 μ ℂ (S v) =
      ∫ t, ψ t • compactLeftRegular μ (a t) v ∂ν := by
  let J := ContinuousMap.toLp (E := V) 2 μ ℂ
  let A (v : Lp V 2 μ) := ∫ t, ψ t • compactLeftRegular μ (a t) v ∂ν
  have hnorm (v : Lp V 2 μ) : ∀ᵐ t ∂ν, ‖ψ t • compactLeftRegular μ (a t) v‖ ≤ M * ‖v‖ :=
    hM.mono fun t ht => by
      rw [norm_smul, norm_compactLeftRegular]
      exact mul_le_mul_of_nonneg_right ht (norm_nonneg _)
  have hInt (v : Lp V 2 μ) : Integrable (fun t => ψ t • compactLeftRegular μ (a t) v) ν :=
    ⟨(hψ.smul ((isContinuousRepresentation_compactLeftRegular (V := V) μ).comp
      (ha.prodMk continuous_const))).aestronglyMeasurable, HasFiniteIntegral.of_bounded (hnorm v)⟩
  let L : Lp V 2 μ →ₗ[ℂ] Lp V 2 μ :=
    { toFun := A
      map_add' := fun v w => by
        simp only [A, map_add, smul_add, integral_add (hInt v) (hInt w)]
      map_smul' := fun c v => by
        simp only [A, map_smul, smul_comm (ψ _) c, integral_smul, RingHom.id_apply] }
  have hAc : Continuous A := (L.mkContinuous (M * ν.real univ) (fun v => by
    change ‖A v‖ ≤ _
    rw [mul_right_comm]
    exact norm_integral_le_of_norm_le_const (hnorm v))).continuous
  have hd : DenseRange J := ContinuousMap.toLp_denseRange V μ ℂ (by norm_num)
  have hEq : (fun v => J (S v)) = A := hd.equalizer (J.continuous.comp S.continuous) hAc (by
    funext u
    change J (S (J u)) = A (J u)
    rw [hS]
    have hu : Integrable (fun t => ψ t • compactLeftTranslate (a t)⁻¹ u) ν := by
      refine ⟨(hψ.smul (continuous_compactLeftTranslate.comp
        (ha.inv.prodMk continuous_const))).aestronglyMeasurable, ?_⟩
      apply HasFiniteIntegral.of_bounded (C := M * ‖u‖)
      filter_upwards [hM] with t ht
      rw [norm_smul]
      refine mul_le_mul ht ((ContinuousMap.norm_le _ (norm_nonneg u)).mpr ?_)
        (norm_nonneg _) ((norm_nonneg _).trans ht)
      intro k
      exact u.norm_coe_le_norm _
    rw [← J.integral_comp_comm hu]
    simp only [A, map_smul, compactLeftRegular_toLp, J])
  exact congrFun hEq v

attribute [local instance] LieRing.ofAssociativeRing
attribute [local instance 50] moduleNormedRing moduleNormedAlgebra moduleNormedRing_completeSpace

variable {𝔸 : Type*} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸]
  {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  (R : RealReductiveGroup 𝔸 G)
  {E : Type*} [Group E] [TopologicalSpace E] [IsTopologicalGroup E] (p : E →* G)
  [T2Space (R.coverMaximalCompact p)] [CompactSpace (R.coverMaximalCompact p)]
  [SecondCountableTopology (R.coverMaximalCompact p)]
  [MeasurableSpace (R.coverMaximalCompact p)] [BorelSpace (R.coverMaximalCompact p)]
  (μ : Measure (R.coverMaximalCompact p)) [μ.IsHaarMeasure] [IsProbabilityMeasure μ]
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [CompleteSpace V]

local notation "K" => R.coverMaximalCompact p
local notation "𝔨" => R.realKAlgebra
local notation "H" => Lp V 2 μ
local notation "J" => ContinuousMap.toLp (E := V) 2 μ ℂ
local notation "λ₂" => compactLeftRegular (V := V) μ

/-- A family of Haar `L²` functions indexed by compact Lie algebra words, in which
prepending a letter gives the corresponding derivative along left multiplication. -/
def RealReductiveGroup.IsCoverCompactL2LeftDerivativeFamily (F : List 𝔨 → H) : Prop :=
  ∀ X w, HasDerivAt (fun t : ℝ =>
    λ₂ (R.compactOneParameter p X (ofAdd t))⁻¹ (F w)) (F (X :: w)) 0

set_option maxHeartbeats 800000 in
/-- Every Haar `L²` family having compact left word derivatives is recovered
in `L²` by a fixed finite sum of continuous representatives of higher words.
The continuous representatives are produced by bounded operators out of
`L²`. The words and the operators are independent of the family. -/
theorem RealReductiveGroup.exists_coverCompactL2Parametrix (hp : IsFiniteCentralCover p) :
    ∃ (N : ℕ) (word : Fin N → List 𝔨) (S : Fin N → H →L[ℂ] C(K, V)),
      ∀ (F : List 𝔨 → H), R.IsCoverCompactL2LeftDerivativeFamily p μ F →
        ∀ w, J (∑ j, S j (F (word j ++ w))) = F w := by
  classical
  let : μ.IsMulRightInvariant := isMulRightInvariant_of_compact μ
  let : μ.IsInvInvariant := isInvInvariant_of_compact μ
  let b := Module.finBasis ℝ 𝔨
  let d := Module.finrank ℝ 𝔨
  let γ (i : Fin d) (t : ℝ) := R.compactOneParameter p (b i) (ofAdd t)
  let a := curveProd γ
  have hγc (i : Fin d) : Continuous (γ i) :=
    (R.continuous_compactOneParameter p hp (b i)).comp continuous_ofAdd
  have hγm (i : Fin d) (s t : ℝ) : γ i (s + t) = γ i s * γ i t := by
    exact map_mul (R.compactOneParameter p (b i)) (ofAdd s) (ofAdd t)
  have ha : Continuous a := continuous_curveProd γ hγc
  obtain ⟨ε, hε, c, hc, hvol⟩ := R.exists_coverCompactProductVolume_le p hp b μ
  let ν : Measure (Fin d → ℝ) := volume.restrict (closedBall 0 ε)
  have hball : IsCompact (closedBall (0 : Fin d → ℝ) ε) := isCompact_closedBall 0 ε
  let : IsFiniteMeasure ν := isFiniteMeasure_restrict.mpr (hball.measure_lt_top (μ := volume)).ne
  let W := { F : List 𝔨 → H // R.IsCoverCompactL2LeftDerivativeFamily p μ F } × List 𝔨
  let e (z : W) := z.1.val z.2
  let op (i : Fin d) (z : W) : W := (z.1, -(b i) :: z.2)
  have hπ (v : H) : Continuous fun k => λ₂ k v :=
    (isContinuousRepresentation_compactLeftRegular (V := V) μ).comp
      (continuous_id.prodMk continuous_const)
  have hD (i : Fin d) (z : W) (s : ℝ) :
      HasDerivAt (fun t : ℝ => λ₂ (γ i t) (e z)) (λ₂ (γ i s) (e (op i z))) s := by
    apply hasDerivAt_orbit_of_hasDerivAt_zero λ₂ (hγm i)
    have h := z.1.property (-(b i)) z.2
    simpa only [e, op, γ, R.compactOneParameter_neg p hp, inv_inv] using h
  obtain ⟨N, word, ψ, hψ, he⟩ :=
    exists_sum_integral_curveProd_of_hasDerivAt λ₂ hπ e hε γ op hγc hγm hD
  have hbound (j : Fin N) : ∃ M, ∀ᵐ t ∂ν, ‖ψ j t‖ ≤ M := by
    obtain ⟨M, hM⟩ := (hball.image (hψ j).1.norm).bddAbove
    exact ⟨M, (ae_restrict_mem measurableSet_closedBall).mono fun t ht => hM ⟨t, ht, rfl⟩⟩
  choose M hM using hbound
  choose S hS using fun j =>
    exists_compactLeftKernelL2 (V := V) μ ν ha (hψ j).1 (hM j) c hc hvol
  have hfold (l : List (Fin d)) (z : W) :
      l.foldr op z = (z.1, l.map (fun i => -(b i)) ++ z.2) := by
    induction l with
    | nil => rfl
    | cons i l ih => simp only [List.foldr_cons, ih, op, List.map_cons, List.cons_append]
  refine ⟨N, fun j => (word j).map (fun i => -(b i)), S, fun F hF w => ?_⟩
  let z : W := (⟨F, hF⟩, w)
  have hs (j : Fin N) (v : H) :
      J (S j v) = ∫ t, ψ j t • λ₂ (a t) v := by
    rw [toLp_comp_compactLeftKernel μ ν ha (hψ j).1 (hM j) (S j) (hS j)]
    change (∫ t in closedBall 0 ε, ψ j t • λ₂ (a t) v) = _
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro t ht
    have ht' : t ∉ tsupport (ψ j) := fun h => ht ((hψ j).2 h)
    rw [image_eq_zero_of_notMem_tsupport ht', zero_smul]
  rw [map_sum]
  simp_rw [hs]
  simpa only [hfold, e, z, a] using (he z).symm

end Langlands.RealReductive
