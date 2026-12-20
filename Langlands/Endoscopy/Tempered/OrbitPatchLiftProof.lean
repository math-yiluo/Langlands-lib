import Langlands.Endoscopy.Tempered.OrbitPatchLiftStatement
import Langlands.Endoscopy.Tempered.ExponentialFactorProof

/-! # Shrinking orbit patches via the strict differential -/

noncomputable section
open scoped Topology NNReal
namespace Langlands.Endoscopy.Tempered
open Filter NormedSpace HarmonicAnalysis.UnitConjugation

universe f g y v

namespace OrbitPatchLift

variable {F : Type f} [NontriviallyNormedField F]
  {Y : Type y} [NormedAddCommGroup Y] [NormedSpace F Y]
  {G : Type g} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [MulAction G Y]
  {A : Type v} [NormedRing A] [NormedAlgebra F A]

omit [IsTopologicalGroup G] in
private theorem differential [CharZero F] [IsUltrametricDist F] [CompleteSpace A]
    (i : Y →L[F] A) (ρ : G →* A) (e : OpenPartialHomeomorph Y G)
    (x : Y) (d : Y →L[F] Y) (hi : Topology.IsEmbedding i) (he : 0 ∈ e.source)
    (hrep : ∀ m ∈ e.source, ρ (e m) = exp (i m))
    (ha : ∀ g : G, i (g • x) = ρ g * i x * ρ g⁻¹)
    (hd : ∀ m, i (d m) = i x * i m - i m * i x) :
    HasStrictFDerivAt (fun m => (e m)⁻¹ • x - x) d 0 := by
  have hE (j : Y →L[F] A) : HasStrictFDerivAt (fun m => exp (j m)) j 0 := by
    have hexp : HasStrictFDerivAt exp (1 : A →L[F] A) (j 0) := by
      rw [map_zero]
      exact hasStrictFDerivAt_exp_zero_of_radius_pos (exponentialPositiveRadius F A)
    exact hexp.comp 0 j.hasStrictFDerivAt
  let H := fun m => exp (-i m) * i x * exp (i m)
  have hH : HasStrictFDerivAt H (i ∘L d) 0 := by
    refine (((hE (-i)).mul_const' (i x)).mul' (hE i)).congr_fderiv ?_
    ext m
    simp [hd, sub_eq_add_neg]
  have hh : (i ∘ fun m => (e m)⁻¹ • x) =ᶠ[𝓝 0] H := by
    have hball : ∀ᶠ m in 𝓝 (0 : Y), i m ∈ Metric.eball 0 (expSeries F A).radius :=
      (i.continuous.tendsto 0).eventually (p := fun a => a ∈ Metric.eball 0 (expSeries F A).radius) (by
        rw [map_zero]
        exact Metric.eball_mem_nhds _ (exponentialPositiveRadius F A))
    filter_upwards [e.open_source.mem_nhds he, hball] with m hm hb
    have hn : -i m ∈ Metric.eball 0 (expSeries F A).radius := by
      simpa [Metric.mem_eball] using hb
    have hinv : ρ (e m)⁻¹ = exp (-i m) := by
      have h₁ : exp (-i m) * ρ (e m) = 1 := by
        rw [hrep m hm, ← exp_add_of_commute_of_mem_ball (Commute.refl _).neg_left hn hb,
          neg_add_cancel, exp_zero]
      calc
        _ = exp (-i m) * ρ (e m) * ρ (e m)⁻¹ := by rw [h₁, one_mul]
        _ = _ := by rw [mul_assoc, ← map_mul, mul_inv_cancel, map_one, mul_one]
    change i ((e m)⁻¹ • x) = _
    rw [ha, inv_inv, hinv, hrep m hm]
  apply HasStrictFDerivAt.sub_const
  refine HasStrictFDerivAt.of_comp_of_isEmbedding (f := i) (g := fun m => (e m)⁻¹ • x)
    ?_ i.hasStrictFDerivAt hi hH hh
  exact hi.isInducing.continuousAt_iff.mpr (hH.continuousAt.congr hh.symm)

omit [IsTopologicalGroup G] in
private theorem fixes (i : Y →L[F] A) (ρ : G →* A) (e : OpenPartialHomeomorph Y G)
    (x : Y) (d : Y →ₗ[F] Y) (hi : Topology.IsEmbedding i)
    (hrep : ∀ m ∈ e.source, ρ (e m) = exp (i m))
    (ha : ∀ g : G, i (g • x) = ρ g * i x * ρ g⁻¹)
    (hd : ∀ m, i (d m) = i x * i m - i m * i x)
    (m : Y) (hm : m ∈ e.source) (hz : d m = 0) : (e m)⁻¹ • x = x := by
  have hc : Commute (i x) (i m) := sub_eq_zero.mp (by rw [← hd, hz, map_zero])
  apply hi.injective
  rw [ha, inv_inv, mul_assoc, hrep m hm, hc.exp_right.eq, ← hrep m hm, ← mul_assoc,
    ← map_mul, inv_mul_cancel, map_one, one_mul]

private theorem relative [CompleteSpace F] [FiniteDimensional F Y]
    (d : Y →L[F] Y) (f : Y → Y) (hf : HasStrictFDerivAt f d 0)
    (hz : ∀ᶠ z in 𝓝 0, d z = 0 → f z = 0) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ m in 𝓝 0, ‖f m - d m‖ ≤ ε * ‖d m‖ := by
  let D := d.toLinearMap
  obtain ⟨r, hr⟩ := D.rangeRestrict.exists_rightInverse_of_surjective D.range_rangeRestrict
  obtain ⟨s, hs⟩ := (LinearMap.range D).subtype.exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr (LinearMap.range D).subtype_injective)
  let c := (r.comp s).toContinuousLinearMap
  have hc (y : Y) : d (c (d y)) = d y := by
    have h₁ : s (D y) = D.rangeRestrict y := LinearMap.congr_fun hs (D.rangeRestrict y)
    change D (r (s (D y))) = D y
    rw [h₁]
    exact congrArg Subtype.val (LinearMap.congr_fun hr (D.rangeRestrict y))
  have hp : 0 < ε / (‖c‖ + 1) := by positivity
  let δ : ℝ≥0 := ⟨_, hp.le⟩
  obtain ⟨S, hS, happrox⟩ := hf.approximates_deriv_on_nhds (c := δ) (.inr hp)
  have ht : Tendsto (fun m => m - c (d m)) (𝓝 0) (𝓝 0) := by
    simpa [Pi.sub_def, Function.comp_def] using (continuous_id.sub (c.continuous.comp d.continuous)).tendsto (0 : Y)
  filter_upwards [hS, ht hS, ht.eventually hz] with m hm hm' hfix
  have hz₀ := hfix (by rw [map_sub, hc, sub_self])
  have h := happrox m hm (m - c (d m)) hm'
  rw [hz₀, sub_zero, sub_sub_cancel, hc] at h
  refine h.trans ?_
  calc
    _ ≤ ε / (‖c‖ + 1) * ((‖c‖ + 1) * ‖d m‖) :=
      mul_le_mul_of_nonneg_left ((c.le_opNorm _).trans
        (mul_le_mul_of_nonneg_right (lt_add_one _).le (norm_nonneg _))) hp.le
    _ = ε * ‖d m‖ := by rw [← mul_assoc, div_mul_cancel₀ _ (by positivity)]

private theorem lattice (B : AddSubgroup Y) (ho : IsOpen (B : Set Y))
    (hc : IsCompact (B : Set Y)) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ (s : Fˣ) (a b : Y), ‖a - b‖ ≤ ε * ‖b‖ →
      (a ∈ scaledSubgroup B s ↔ b ∈ scaledSubgroup B s) := by
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (ho.mem_nhds B.zero_mem)
  obtain ⟨C, hC⟩ := isBounded_iff_forall_norm_le.mp hc.isBounded
  have hc₀ := (norm_nonneg (0 : Y)).trans (hC 0 B.zero_mem)
  let δ := r / (C + 1)
  have hδ : 0 < δ := by unfold δ; positivity
  have aux (a b : Y) (hb : b ∈ B) (h : ‖a - b‖ ≤ δ * ‖b‖) : a ∈ B := by
    have hlt : ‖a - b‖ < r := calc
      _ ≤ δ * ‖b‖ := h
      _ < δ * (C + 1) := mul_lt_mul_of_pos_left ((hC b hb).trans_lt (lt_add_one _)) hδ
      _ = r := div_mul_cancel₀ _ (by positivity)
    have ha := hball (Metric.mem_ball.mpr (by rwa [dist_zero_right] : dist (a - b) 0 < r))
    simpa using B.add_mem ha hb
  let ε := min (1 / 2 : ℝ) (δ / 2)
  have hε : 0 < ε := by unfold ε; positivity
  refine ⟨ε, hε, ?_⟩
  intro s a b h
  have he₁ : ε ≤ 1 / 2 := min_le_left _ _
  have he₂ : ε ≤ δ / 2 := min_le_right _ _
  have hi : ‖s⁻¹ • a - s⁻¹ • b‖ ≤ ε * ‖s⁻¹ • b‖ := by
    rw [← smul_sub, Units.smul_def, Units.smul_def, norm_smul, norm_smul, mul_left_comm ε]
    exact mul_le_mul_of_nonneg_left h (norm_nonneg _)
  constructor
  · intro ha
    apply aux _ _ ha
    rw [norm_sub_rev]
    have hbound := norm_le_norm_sub_add (s⁻¹ • b) (s⁻¹ • a)
    rw [norm_sub_rev] at hbound
    have hb : ‖s⁻¹ • b‖ ≤ 2 * ‖s⁻¹ • a‖ := by
      linarith [mul_le_mul_of_nonneg_right he₁ (norm_nonneg (s⁻¹ • b))]
    exact hi.trans ((mul_le_mul_of_nonneg_left hb hε.le).trans
      (by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)))
  · intro hb
    exact aux _ _ hb (hi.trans (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)))

private theorem shrink {t : ℕ → Fˣ} (ht : Tendsto (fun n => (t n : F)) atTop (𝓝 0))
    {B : AddSubgroup Y} (hc : IsCompact (B : Set Y)) {V : Set Y} (hv : V ∈ 𝓝 (0 : Y)) :
    ∀ᶠ n in atTop, (scaledSubgroup B (t n) : Set Y) ⊆ V := by
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp hv
  obtain ⟨C, hC⟩ := isBounded_iff_forall_norm_le.mp hc.isBounded
  have h : Tendsto (fun n => ‖(t n : F)‖ * C) atTop (𝓝 0) := by
    simpa using ht.norm.mul_const C
  filter_upwards [h.eventually (gt_mem_nhds hr)] with n hn
  intro y hy
  apply hball
  rw [Metric.mem_ball, dist_zero_right]
  calc
    ‖y‖ = ‖(t n : F)‖ * ‖(t n)⁻¹ • y‖ := by
      rw [← norm_smul, ← Units.smul_def, smul_inv_smul]
    _ ≤ ‖(t n : F)‖ * C := mul_le_mul_of_nonneg_left (hC _ hy) (norm_nonneg _)
    _ < r := hn

private theorem small_lifts (e : OpenPartialHomeomorph Y G) (x : Y)
    (he : 0 ∈ e.source) (h₀ : e 0 = 1)
    (ha : ∃ a : Y → G, a x = 1 ∧ ContinuousAt a x ∧
      ∀ᶠ y in 𝓝 x, y ∈ MulAction.orbit G x → a y • x = y)
    {U : Set Y} (hu : U ∈ 𝓝 (0 : Y)) :
    ∀ᶠ v in 𝓝 (0 : Y), ∀ g : G, g⁻¹ • x - x = v → ∃ m ∈ U, (e m)⁻¹ • x = g⁻¹ • x := by
  obtain ⟨a, hax, hc, ha⟩ := ha
  have ht : Tendsto (fun v => v + x) (𝓝 0) (𝓝 x) := by
    simpa using (tendsto_id : Tendsto (fun y : Y => y) (𝓝 0) (𝓝 0)).add_const x
  have hg : Tendsto (fun v => (a (v + x))⁻¹) (𝓝 0) (𝓝 (e 0)) := by
    rw [h₀, ← inv_one, ← hax]
    exact (hc.tendsto.comp ht).inv
  have hlog : Tendsto (fun v => e.symm (a (v + x))⁻¹) (𝓝 0) (𝓝 0) := by
    simpa only [e.left_inv he, Function.comp_def] using (e.continuousAt_symm (e.map_source he)).tendsto.comp hg
  filter_upwards [hlog hu, hg (e.open_target.mem_nhds (e.map_source he)), ht.eventually ha]
    with v hv hvt hav
  intro g h
  have hy : g⁻¹ • x = v + x := sub_eq_iff_eq_add.mp h
  refine ⟨e.symm (a (v + x))⁻¹, hv, ?_⟩
  rw [e.right_inv hvt, inv_inv, hy]
  exact hav ⟨g⁻¹, hy⟩

end OrbitPatchLift

open OrbitPatchLift in
/-- The differential lattice identity describes all sufficiently small orbit cells. -/
theorem orbitPatchLift : OrbitPatchLiftStatement.{f,g,y,v} := by
  intro F _ _ _ _ A _ _ _ G _ _ _ Y _ _ _ _ _ i ρ e x d L B t
    hi he h₀ hrep ha hd hsec hlo hlc hbo hbc hmatch ht
  have hfix := fixes i ρ e x d hi hrep ha hd
  let f := fun m => (e m)⁻¹ • x - x
  have hf := differential i ρ e x d.toContinuousLinearMap hi he hrep ha hd
  have hz : ∀ᶠ z in 𝓝 0, d z = 0 → f z = 0 := by
    filter_upwards [e.open_source.mem_nhds he] with z hez hdz
    exact sub_eq_zero.mpr (hfix z hez hdz)
  obtain ⟨ε, hε, htol⟩ := lattice (F := F) B hbo hbc
  have hclose : ∀ᶠ m in 𝓝 0, ∀ s : Fˣ,
      f m ∈ scaledSubgroup B s ↔ d m ∈ scaledSubgroup B s := by
    filter_upwards [relative d.toContinuousLinearMap f hf hz hε] with m hm s
    exact htol s _ _ hm
  obtain ⟨V, hv, hV, htrans⟩ := exponentialFactor i ρ e L 0 hi he h₀ hrep hlo hlc
    (by simp) (by simp)
  have hsub : (fun p : Y × Y => p.1 - p.2) ⁻¹' V ∈ 𝓝 ((0 : Y), (0 : Y)) := by
    apply (continuous_fst.sub continuous_snd).continuousAt.preimage_mem_nhds
    simpa using hv
  rw [nhds_prod_eq, mem_prod_same_iff] at hsub
  obtain ⟨W, hw, hW⟩ := hsub
  let U := W ∩ {m | ∀ s : Fˣ, f m ∈ scaledSubgroup B s ↔ d m ∈ scaledSubgroup B s}
  have hu : U ∈ 𝓝 (0 : Y) := inter_mem hw hclose
  have hlift := small_lifts e x he h₀ hsec hu
  filter_upwards [shrink ht hlc (inter_mem hu hv), shrink ht hbc hlift] with n hsmall hnear
  intro g
  constructor
  · intro hg
    obtain ⟨m, hm, heq⟩ := hnear hg g rfl
    have hdm : d m ∈ scaledSubgroup B (t n) := (hm.2 (t n)).mp (by
      change (e m)⁻¹ • x - x ∈ _
      rwa [heq])
    obtain ⟨u, hu', z, hz', hzu⟩ := AddSubgroup.mem_sup.mp ((hmatch (t n) m).mp hdm)
    have hzm : z + u = m := (add_comm _ _).trans hzu
    have hzV : z ∈ V := by
      have h : m - u ∈ V := hW (a := (m,u)) ⟨hm.1, (hsmall hu').1.1⟩
      rwa [← hzm, add_sub_cancel_right] at h
    have hmem : e m ∈ (fun y => e z * e y) '' (scaledSubgroup L (t n) : Set Y) := by
      rw [← ((htrans (t n) (fun _ h => (hsmall h).2)).1 z hzV).2]
      exact ⟨u, hu', congrArg e hzm⟩
    obtain ⟨w, hw', hwz⟩ := hmem
    refine ⟨e w, ⟨w, hw', rfl⟩, ?_⟩
    change e z * e w = e m at hwz
    rwa [← hwz, mul_inv_rev, mul_smul, hfix z (hV hzV) hz'] at heq
  · rintro ⟨_, ⟨m, hm, rfl⟩, heq⟩
    rw [← heq]
    exact ((hsmall hm).1.2 (t n)).mpr ((hmatch (t n) m).mpr
      (AddSubgroup.mem_sup.mpr ⟨m, hm, 0, AddSubgroup.zero_mem _, add_zero _⟩))

end Langlands.Endoscopy.Tempered
