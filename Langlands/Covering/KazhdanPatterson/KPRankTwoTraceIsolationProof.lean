import Langlands.Covering.KazhdanPatterson.KPRankTwoTraceIsolation
import Langlands.TraceFormula.CuspidalHeckeFamilyIsolation
import Langlands.Automorphic.Unramified.CuspidalSpectralRigidityProof

noncomputable section

set_option autoImplicit false

namespace Langlands.KazhdanPatterson

open Filter MeasureTheory Langlands.Global Langlands.Covering.GenuineAutomorphic
open Langlands.GeneralLinear Langlands.Automorphic NumberField Langlands.Unramified
open IsDedekindDomain KTheory GlobalClassFieldTheory.Reciprocity Langlands.TraceFormula
open NormalizedTwoCocycle.Extension (projection inl)
open Langlands.HarmonicAnalysis MeasureTheory.Measure Langlands.HarmonicAnalysis.Distribution
open scoped ContDiff _root_.Topology

attribute [local instance] trivialCoefficientAction finitePlaceLocalArtinCompletionValuativeRel
  finitePlaceLocalArtinCompletionIsNonarchimedeanLocalField

private theorem smul_norm_le {r : ℝ} (hr : r ∈ Set.Icc 0 1) (c : ℂ) (k : ℕ) :
    ‖r ^ k • c‖ ≤ ‖c‖ := by
  rw [norm_smul, norm_pow, Real.norm_of_nonneg hr.1]
  exact mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ hr.1 hr.2)

private theorem decay_integral {m : Measure ℝ} {u : ℝ → ℝ} {d : ℝ → ℂ}
    (hu : AEStronglyMeasurable u m) (hlt : ∀ᵐ x ∂m, u x ∈ Set.Ico 0 1) (hd : Integrable d m) :
    Tendsto (fun k : ℕ => ∫ x, u x ^ k • d x ∂m) atTop (𝓝 0) := by
  have t : Tendsto (fun k : ℕ => ∫ x, u x ^ k • d x ∂m) atTop (𝓝 (∫ _ : ℝ, (0 : ℂ) ∂m)) := by
    refine tendsto_integral_of_dominated_convergence (fun x => ‖d x‖)
      (fun k => (hu.pow k).smul hd.aestronglyMeasurable) hd.norm ?_ ?_
    · intro k
      filter_upwards [hlt] with x hx
      exact smul_norm_le ⟨hx.1, hx.2.le⟩ _ _
    · filter_upwards [hlt] with x hx
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hx.1 hx.2).smul_const (d x)
  simpa using t

section Moments

variable {I W : Type} {h : I → W → ℝ} {w₀ : W} {c : I → ℂ} {b : ℂ}

private theorem KPTracePowerMoments.finite_cut (hm : KPTracePowerMoments h w₀ c b)
    (hh : ∀ i w, h i w ∈ Set.Icc 0 1) (T : Finset W) (hT : w₀ ∈ T) :
    ∑' i, {i | ∀ w ∈ T, h i w = 1}.indicator c i = b := by
  classical
  obtain ⟨m, u, d, hu, hlt, hd, he⟩ := hm T hT
  have hs : Summable c := by simpa using (he 0).summable
  let r (i : I) := ∏ w ∈ T, h i w
  have hr (i : I) : r i ∈ Set.Icc 0 1 :=
    ⟨Finset.prod_nonneg (fun w _ => (hh i w).1),
      Finset.prod_le_one₀ (fun w _ => (hh i w).1) (fun w _ => (hh i w).2)⟩
  have t (i : I) : Tendsto (fun k : ℕ => r i ^ k • c i) atTop
      (𝓝 ({i | ∀ w ∈ T, h i w = 1}.indicator c i)) := by
    by_cases hi : ∀ w ∈ T, h i w = 1
    · have hri : r i = 1 := Finset.prod_eq_one hi
      rw [Set.indicator_of_mem (show i ∈ {i | ∀ w ∈ T, h i w = 1} from hi)]
      simp [hri]
    rw [Set.indicator_of_notMem (show i ∉ {i | ∀ w ∈ T, h i w = 1} from hi)]
    push Not at hi
    obtain ⟨w, hw, hn⟩ := hi
    have hl : r i < 1 := by
      dsimp [r]
      rw [← Finset.mul_prod_erase T (h i) hw]
      exact lt_of_le_of_lt (mul_le_of_le_one_right (hh i w).1
        (Finset.prod_le_one₀ (fun v _ => (hh i v).1) (fun v _ => (hh i v).2)))
        ((hh i w).2.lt_of_ne hn)
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (hr i).1 hl).smul_const (c i)
  have H := tendsto_tsum_of_dominated_convergence hs.norm t
    (Eventually.of_forall fun k i => smul_norm_le (hr i) (c i) k)
  dsimp only [r] at H
  simp_rw [fun k => (he k).tsum_eq] at H
  exact tendsto_nhds_unique H (by simpa using (decay_integral hu hlt hd).const_add b)

/-- Keep exactly the terms at which every outside multiplier attains one. -/
theorem KPTracePowerMoments.hasSum (hm : KPTracePowerMoments h w₀ c b)
    (hh : ∀ i w, h i w ∈ Set.Icc 0 1) :
    HasSum (fun i : {i // ∀ w, h i w = 1} => c i.val) b := by
  classical
  obtain ⟨_, _, _, _, _, _, h0⟩ := hm {w₀} (Finset.mem_singleton_self _)
  have hs : Summable c := by simpa using (h0 0).summable
  let s (T : Finset W) := {i | ∀ w ∈ T, h i w = 1}
  let S := {i | ∀ w, h i w = 1}
  have t (i : I) : Tendsto (fun T => (s T).indicator c i) atTop (𝓝 (S.indicator c i)) := by
    apply tendsto_const_nhds.congr'
    by_cases hi : ∀ w, h i w = 1
    · exact Eventually.of_forall fun T => by simp [S, s, hi]
    obtain ⟨w, hw⟩ := not_forall.mp hi
    filter_upwards [eventually_ge_atTop ({w} : Finset W)] with T hT
    have hne : i ∉ s T := fun hmem => hw (hmem w (hT (Finset.mem_singleton_self w)))
    rw [Set.indicator_of_notMem hne, Set.indicator_of_notMem (show i ∉ S from fun H => hw (H w))]
  have hb (T : Finset W) (i : I) : ‖(s T).indicator c i‖ ≤ ‖c i‖ := by
    by_cases hi : i ∈ s T <;> simp [hi]
  have H := tendsto_tsum_of_dominated_convergence hs.norm t (Eventually.of_forall hb)
  have he : ∑' i, S.indicator c i = b := by
    apply tendsto_nhds_unique H
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_ge_atTop ({w₀} : Finset W)] with T hT
    exact (hm.finite_cut hh T (hT (Finset.mem_singleton_self w₀))).symm
  rw [← he, ← tsum_subtype S c]
  exact (hs.subtype S).hasSum

end Moments

private theorem exists_detecting_profile {ψ : ℝ → ℂ} (hψ : Continuous ψ) (h0 : ψ 0 ≠ 0) :
    ∃ g : ℝ → ℝ, ContDiff ℝ ∞ g ∧ HasCompactSupport g ∧ tsupport g ⊆ Set.Ioi 0 ∧
      (∫ x, g x • ψ x) ≠ 0 := by
  by_contra! h
  have hz : ∀ᵐ x ∂volume, x ∈ Set.Ioi (0 : ℝ) → ψ x = 0 :=
    isOpen_Ioi.ae_eq_zero_of_integral_contDiff_smul_eq_zero
      (hψ.locallyIntegrable.locallyIntegrableOn _) h
  let U := Set.Ioi (0 : ℝ) ∩ {x | ψ x ≠ 0}
  have ho : IsOpen U := isOpen_Ioi.inter (isOpen_ne_fun hψ continuous_const)
  have hne : U.Nonempty := by
    have h1 : ∀ᶠ x in 𝓝[>] (0 : ℝ), ψ x ≠ 0 :=
      (hψ.continuousAt.eventually_ne h0).filter_mono nhdsWithin_le_nhds
    exact (eventually_mem_nhdsWithin.and h1).exists
  apply (ho.measure_pos volume hne).ne'
  exact measure_eq_zero_iff_ae_notMem.mpr (hz.mono fun _ hx hmem => hmem.2 (hx hmem.1))

set_option maxHeartbeats 1500000 in
/-- The selected indices are all covering indices, and the same weights work
for every admissible pair of tests. -/
theorem KPRankTwoTraceExpansion.isolate {K : Type} [Field K] [NumberField K]
    [CompactSpace (AdeleQuotient K)] {C : PositiveRankCuspidalClass K}
    {V : Finset (Global.FinitePlace K)} {I F G : Type}
    {lift : I → Global.FinitePlace K → Prop} {P : F → G → Prop} {p : I → G → ℂ} {q : F → ℂ}
    (H : KPRankTwoTraceExpansion C V lift P p q) :
    ∃ (A : Set I) (a : I → ℂ) (b : ℂ), b ≠ 0 ∧ (∀ i : A, ∀ v ∉ V, lift i.val v) ∧
      ∀ f ft, P f ft → HasSum (fun i : A => a i.val * p i.val ft) (b * q f) := by
  obtain ⟨J, w₀, h, ψ, hh, hlift, hj, hψ, h0, hm⟩ := H
  obtain ⟨g, hg, hc, ht, hb⟩ := exists_detecting_profile hψ h0
  obtain ⟨a, ha⟩ := hm g hg hc ht
  let S (i : I ⊕ J) := ∀ w, h i w = 1
  let A := {i : I | S (.inl i)}
  refine ⟨A, a, _, hb, fun i v hv => hlift i.val ⟨v, hv⟩ (i.property ⟨v, hv⟩), ?_⟩
  have hnot (j : J) : ¬ S (.inr j) := by
    intro H'
    obtain ⟨D, s, u, hd, hs, hu, hl⟩ := hj j
    apply hd
    refine HeckeIsolation.eq_ofCuspidal_of_sameEulerPolynomials
      (Automorphic.Unramified.cuspidalSpectralRigidity.{0, 0}.2.2 K) hs hu ?_
    have hv : ∀ᶠ v in cofinite, v ∉ V := V.finite_toSet.compl_mem_cofinite
    filter_upwards [hv, hl] with v hv' hl' h₁ h₂
    exact hl' hv' h₁ h₂ (H' ⟨v, hv'⟩)
  let e : A ≃ {k // S k} := Equiv.ofBijective (fun i => ⟨.inl i.val, i.property⟩) (by
    constructor
    · exact fun _ _ he => Subtype.ext (Sum.inl.inj (congrArg Subtype.val he))
    · rintro ⟨i | j, hi⟩
      · exact ⟨⟨i, hi⟩, rfl⟩
      · exact (hnot j hi).elim)
  intro f ft hp
  obtain ⟨z, hz⟩ := ha f ft hp
  exact (e.hasSum_iff (f := fun k => Sum.elim (fun i => a i * p i ft) z k.val)).mpr
    (hz.hasSum hh)

private theorem projection_formula {G F : Type} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [T2Space G] [LocallyCompactSpace G] [TotallyDisconnectedSpace G]
    [Field F] {n : ℕ} [NeZero n] [Fintype (rootsOfUnity n F)]
    (hr : (primitiveRoots n F).Nonempty) (j : rootsOfUnity n F →* G)
    (ε : rootsOfUnity n F →* ℂˣ) (ft : SchwartzBruhat G) :
    (antiGenuineProjection j ε ft : G → ℂ) =
      (fun y => (n : ℂ)⁻¹ * ∑ᶠ z : rootsOfUnity n F, (ε z : ℂ) * ft (j z * y)) := by
  obtain ⟨ζ, hζ⟩ := hr
  funext y
  rw [antiGenuineProjection_apply, finsum_eq_sum_of_fintype, ← Nat.card_eq_fintype_card,
    ((mem_primitiveRoots (NeZero.pos n)).mp hζ).card_rootsOfUnity]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 8000000 in
/-- Isolate the cusp and apply the result to the anti-genuine projections of the
covering tests. -/
theorem kpRankTwoTraceIsolation : KPRankTwoTraceIsolationStatement := by
  classical
  intro H K _ _ _ n _ hn hζ hc ρ J hJ s hs hcoeff hTor _ _ hopen hloc ε hε e he he' ν hν
    hν₀ hfin S htriv hsph hmetic
  obtain ⟨V₀, hV₀⟩ := H K n hn hζ hc ρ J hJ s hs hcoeff hTor hopen hloc ε hε e he he' ν hν
    hν₀ hfin S htriv hsph hmetic
  refine ⟨V₀, ?_⟩
  intro V hV G W _ _ τ D hτ hlocal L μ hμ
  let : ∀ v, TopologicalSpace (G v) := fun v => (D v).topology
  have : ∀ v, IsTopologicalGroup (G v) := fun v => (D v).isTopologicalGroup
  have : ∀ v, T2Space (G v) := fun v => (D v).t2Space
  have : ∀ v, LocallyCompactSpace (G v) := fun v => (D v).locallyCompactSpace
  have : ∀ v, TotallyDisconnectedSpace (G v) := fun v => by
    let F := (HeightOneSpectrum.adicAbv K v.1).Completion
    have := LocalFieldTopology.generalLinear_totallyDisconnectedSpace F 2
    exact (D v).totallyDisconnectedSpace
  let : ∀ v, MeasurableSpace (G v) := fun _ => borel _
  have : ∀ v, BorelSpace (G v) := fun _ => ⟨rfl⟩
  obtain ⟨m, hm, I, X, U, add, modU, π, hπ, hX, h⟩ := hV₀ V hV W τ D hτ hlocal μ
  obtain ⟨A, a, b, hb, hlift, hsum⟩ := h.isolate
  refine ⟨m, hm, A, fun i => X i.val, fun i => U i.val, fun i => add i.val, fun i => modU i.val,
    fun i => π i.val, fun i => hπ i.val, fun i => ⟨(hX i.val).1, hlift i, (hX i.val).2⟩,
    fun i => a i.val, b, hb, ?_⟩
  intro f ft hmatch
  let : ∀ v : V, Fintype (rootsOfUnity n (HeightOneSpectrum.adicAbv K v.1).Completion) :=
    fun _ => Fintype.ofFinite _
  let j := fun v : V => inl (kpFinitePlaceTwistedCocycle hζ v.1 0 hc ρ)
  let χ := fun v : V => (kpFinitePlaceCoefficientCharacter hζ v.1 ε hε).val
  specialize hsum f (fun v => antiGenuineProjection (j v) (χ v) (ft v)) (by
    intro v
    refine ⟨isAntiGenuine_antiGenuineProjection (j v) (χ v) (ft v), ?_⟩
    intro x hx
    rw [projection_formula (primitiveRoots_finitePlaceCompletion_nonempty hζ v.1)]
    exact hmatch v x hx)
  convert hsum using 1
  funext i
  refine congrArg (a i.val * ·) (Finset.prod_congr rfl fun v _ => ?_)
  exact (distribution_antiGenuineProjection (μ v) (π i.val v) (hπ i.val v) (j v) (χ v)
    (kpFinitePlace_genuine_of_isotypic (r' := 1) (π := π i.val v) hζ v.1 0 hc ρ hJ s hs hε (hX i.val).1
      ((hX i.val).2 v).1 ((hX i.val).2 v).2) (ft v)).symm

end Langlands.KazhdanPatterson
