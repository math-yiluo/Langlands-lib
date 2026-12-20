import Langlands.Endoscopy.Tempered.ExponentialFactorStatement
import Mathlib.Analysis.Calculus.FDeriv.OfCompLeft
import Mathlib.Analysis.Calculus.FDeriv.Mul

/-! # Strict derivatives of multiplication in exponential coordinates -/

noncomputable section
open scoped Topology NNReal
namespace Langlands.Endoscopy.Tempered
open Filter NormedSpace HarmonicAnalysis.UnitConjugation

universe f g y v

namespace ExponentialFactor

variable {F : Type f} [NontriviallyNormedField F]
    {Y : Type y} [NormedAddCommGroup Y] [NormedSpace F Y]
    {G : Type g} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

/-- A relative error bound that works on every homothetic copy. -/
private theorem tolerance (F : Type f) [NontriviallyNormedField F] [NormedSpace F Y]
    {L : AddSubgroup Y} (ho : IsOpen (L : Set Y)) (hc : IsCompact (L : Set Y)) :
    ∃ ε : ℝ≥0, 0 < ε ∧ ∀ (t : Fˣ) (a b : Y), b ∈ scaledSubgroup L t →
      ‖a - b‖ ≤ (ε : ℝ) * ‖b‖ → a ∈ scaledSubgroup L t := by
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (ho.mem_nhds L.zero_mem)
  obtain ⟨C, hC⟩ := isBounded_iff_forall_norm_le.mp hc.isBounded
  have hC₀ := (norm_nonneg (0 : Y)).trans (hC 0 L.zero_mem)
  have hp : 0 < r / (C + 1) := by positivity
  refine ⟨⟨_, hp.le⟩, hp, ?_⟩
  intro t a b hb hab
  change t⁻¹ • b ∈ L at hb
  change t⁻¹ • a ∈ L
  have hlt : ‖t⁻¹ • (a - b)‖ < r := by
    calc
      _ = ‖(↑t⁻¹ : F)‖ * ‖a - b‖ := norm_smul (↑t⁻¹ : F) _
      _ ≤ ‖(↑t⁻¹ : F)‖ * (r / (C + 1) * ‖b‖) :=
        mul_le_mul_of_nonneg_left hab (norm_nonneg _)
      _ = r / (C + 1) * ‖t⁻¹ • b‖ := by rw [Units.smul_def, norm_smul, mul_left_comm]
      _ < r / (C + 1) * (C + 1) :=
        mul_lt_mul_of_pos_left ((hC _ hb).trans_lt (lt_add_one _)) hp
      _ = r := div_mul_cancel₀ _ (by positivity)
  have hm := hball (Metric.mem_ball.mpr (by rwa [dist_zero_right] : dist (t⁻¹ • (a - b)) 0 < r))
  rw [smul_sub] at hm
  simpa using L.add_mem hm hb

private def law (e : OpenPartialHomeomorph Y G) (p : Y × Y) : Y :=
  e.symm (e p.1 * e p.2)

private def plus (F : Type f) [NontriviallyNormedField F] [NormedSpace F Y] :
    Y × Y →L[F] Y :=
  ContinuousLinearMap.fst F Y Y + ContinuousLinearMap.snd F Y Y

private theorem derivative [IsUltrametricDist F] [CharZero F]
    {A : Type v} [NormedRing A] [NormedAlgebra F A] [CompleteSpace A]
    (i : Y →L[F] A) (ρ : G →* A) (e : OpenPartialHomeomorph Y G)
    (hi : Topology.IsEmbedding i) (he : 0 ∈ e.source) (h₀ : e 0 = 1)
    (hrep : ∀ x ∈ e.source, ρ (e x) = exp (i x)) :
    HasStrictFDerivAt (law e) (plus F) 0 ∧
      ∀ᶠ p in 𝓝 (0 : Y × Y), e (law e p) = e p.1 * e p.2 := by
  let E := fun x => ρ (e x)
  have hE : HasStrictFDerivAt E i 0 := by
    have hexp : HasStrictFDerivAt exp (1 : A →L[F] A) (i 0) := by
      rw [map_zero]
      exact hasStrictFDerivAt_exp_zero_of_radius_pos (exponentialPositiveRadius F A)
    refine (hexp.comp 0 i.hasStrictFDerivAt).congr_of_eventuallyEq ?_
    filter_upwards [e.open_source.mem_nhds he] with x hx using (hrep x hx).symm
  have hmul : ContinuousAt (fun p : Y × Y => e p.1 * e p.2) 0 :=
    ((e.continuousAt he).comp (f := Prod.fst) continuousAt_fst).mul
      ((e.continuousAt he).comp (f := Prod.snd) continuousAt_snd)
  have ht : e (0 : Y) * e 0 ∈ e.target := by
    rw [h₀, mul_one, ← h₀]
    exact e.map_source he
  have hprod : ∀ᶠ p in 𝓝 (0 : Y × Y), e (law e p) = e p.1 * e p.2 := by
    filter_upwards [hmul (e.open_target.mem_nhds ht)] with p hp using e.right_inv hp
  refine ⟨?_, hprod⟩
  have hd : HasStrictFDerivAt (fun p : Y × Y => E p.1 * E p.2) (i ∘L plus F) 0 := by
    refine ((hE.comp (0 : Y × Y) hasStrictFDerivAt_fst).mul'
      (hE.comp (0 : Y × Y) hasStrictFDerivAt_snd)).congr_fderiv ?_
    apply ContinuousLinearMap.ext
    intro p
    simp [E, plus, h₀, add_comm]
  have hz : law e 0 = 0 := by
    change e.symm (e 0 * e 0) = 0
    rw [h₀, mul_one, ← h₀, e.left_inv he]
  refine HasStrictFDerivAt.of_comp_of_isEmbedding (f := E) (g := law e)
    ((e.continuousAt_symm ht).comp (f := fun p : Y × Y => e p.1 * e p.2) hmul)
    (by rw [hz]; exact hE) hi hd ?_
  filter_upwards [hprod] with p hp
  change ρ (e (law e p)) = ρ (e p.1) * ρ (e p.2)
  rw [hp, map_mul]

omit [IsTopologicalGroup G] in
private theorem factor [CompleteSpace Y]
    {e : OpenPartialHomeomorph Y G} (he : 0 ∈ e.source) (h₀ : e 0 = 1)
    (hd : HasStrictFDerivAt (law e) (plus F) 0)
    (hm : ∀ᶠ p in 𝓝 (0 : Y × Y), e (law e p) = e p.1 * e p.2)
    {L : AddSubgroup Y} (ho : IsOpen (L : Set Y)) (hc : IsCompact (L : Set Y))
    (q : Y →L[F] Y) (hq : ∀ x, q (q x) = q x) (hL : ∀ x ∈ L, q x ∈ L) :
    ∃ V ∈ 𝓝 (0 : Y), ∀ t : Fˣ, (scaledSubgroup L t : Set Y) ⊆ V →
      ∀ x ∈ scaledSubgroup L t, ∃ r ∈ scaledSubgroup L t, ∃ s ∈ scaledSubgroup L t,
        q r = r ∧ q s = 0 ∧ e x = e r * e s := by
  let p := q.prod (ContinuousLinearMap.id F Y - q)
  let f := law e ∘ p
  let I := ContinuousLinearEquiv.refl F Y
  have hf : HasStrictFDerivAt f (I : Y →L[F] Y) 0 := by
    have hdp : HasStrictFDerivAt (law e) (plus F) (p 0) := by rw [map_zero]; exact hd
    refine (hdp.comp 0 p.hasStrictFDerivAt).congr_fderiv ?_
    apply ContinuousLinearMap.ext
    intro x
    change q x + (x - q x) = x
    exact add_sub_cancel _ _
  have hf₀ : f 0 = 0 := by
    rw [show f 0 = law e (p 0) from rfl, map_zero]
    change e.symm (e 0 * e 0) = 0
    rw [h₀, mul_one, ← h₀, e.left_inv he]
  let g := hf.localInverse f I 0
  have hg₀ : g 0 = 0 := by
    simpa only [hf₀] using (show g (f 0) = 0 from hf.localInverse_apply_image)
  have hg : HasStrictFDerivAt g (I.symm : Y →L[F] Y) 0 := by
    have h := hf.to_localInverse
    rw [hf₀] at h
    exact h
  have hfg : ∀ᶠ x in 𝓝 (0 : Y), f (g x) = x := by
    have h := hf.eventually_right_inverse
    rw [hf₀] at h
    exact h
  have hpg : Tendsto (fun x => p (g x)) (𝓝 0) (𝓝 0) := by
    have h := p.continuous.continuousAt.tendsto.comp hg.continuousAt.tendsto
    rw [hg₀, map_zero] at h
    exact h
  obtain ⟨ε, hε, ht⟩ := tolerance F ho hc
  obtain ⟨S, hs, happrox⟩ := hg.approximates_deriv_on_nhds (.inr hε)
  refine ⟨S ∩ {x | f (g x) = x} ∩ {x | e (law e (p (g x))) = e (p (g x)).1 * e (p (g x)).2},
    inter_mem (inter_mem hs hfg) (hpg.eventually hm), ?_⟩
  intro t hsub x hx
  obtain ⟨⟨hxs, hxf⟩, hxm⟩ := hsub hx
  have hgx : g x ∈ scaledSubgroup L t := by
    apply ht t _ x hx
    have h := happrox x hxs 0 (mem_of_mem_nhds hs)
    rw [hg₀, sub_zero, sub_zero] at h
    exact h
  have hqx : q (g x) ∈ scaledSubgroup L t := by
    change t⁻¹ • q (g x) ∈ L
    rw [Units.smul_def, ← map_smul]
    exact hL _ hgx
  refine ⟨_, hqx, _, (scaledSubgroup L t).sub_mem hgx hqx, hq _, ?_, ?_⟩
  · rw [map_sub, hq, sub_self]
  · change e (f (g x)) = e (q (g x)) * e (g x - q (g x)) at hxm
    rw [show f (g x) = x from hxf] at hxm
    exact hxm

private theorem translate
    {e : OpenPartialHomeomorph Y G} (he : 0 ∈ e.source) (h₀ : e 0 = 1)
    (hd : HasStrictFDerivAt (law e) (plus F) 0)
    (hm : ∀ᶠ p in 𝓝 (0 : Y × Y), e (law e p) = e p.1 * e p.2)
    {L : AddSubgroup Y} (ho : IsOpen (L : Set Y)) (hc : IsCompact (L : Set Y)) :
    ∃ V ∈ 𝓝 (0 : Y), V ⊆ e.source ∧ ∀ t : Fˣ,
      let B := scaledSubgroup L t
      (B : Set Y) ⊆ V → ∀ x ∈ V, (fun y => x + y) '' (B : Set Y) ⊆ e.source ∧
        (fun y => e (x + y)) '' (B : Set Y) = (fun y => e x * e y) '' (B : Set Y) := by
  obtain ⟨ε, hε, ht⟩ := tolerance F ho hc
  obtain ⟨R, hr, happrox⟩ := hd.approximates_deriv_on_nhds (.inr hε)
  have hpair : R ∩ {p | e (law e p) = e p.1 * e p.2} ∈ 𝓝 ((0, 0) : Y × Y) :=
    inter_mem hr hm
  rw [nhds_prod_eq, mem_prod_same_iff] at hpair
  obtain ⟨S, hs, hsub⟩ := hpair
  have hdiff (u v w : Y) (hu : u ∈ S) (hv : v ∈ S) (hw : w ∈ S)
      (t : Fˣ) (hb : v - w ∈ scaledSubgroup L t) :
      law e (u, v) - law e (u, w) ∈ scaledSubgroup L t := by
    apply ht t _ _ hb
    have h := happrox (u, v) (hsub ⟨hu, hv⟩).1 (u, w) (hsub ⟨hu, hw⟩).1
    simpa [Prod.norm_def, plus] using h
  have hsum : {p : Y × Y | p.1 + p.2 ∈ S ∩ e.source} ∈ 𝓝 ((0, 0) : Y × Y) := by
    apply (continuous_fst.add continuous_snd).continuousAt
    simpa using inter_mem hs (e.open_source.mem_nhds he)
  rw [nhds_prod_eq, mem_prod_same_iff] at hsum
  obtain ⟨W, hw, hW⟩ := hsum
  have h₁ : (1 : G) ∈ e.target := h₀ ▸ e.map_source he
  have hinv : Tendsto (fun x => (e x)⁻¹) (𝓝 0) (𝓝 1) := by
    have h : Tendsto (fun x => (e x)⁻¹) (𝓝 0) (𝓝 ((e 0)⁻¹)) :=
      (e.continuousAt he).tendsto.inv
    rwa [h₀, inv_one] at h
  have hback : Tendsto (fun x => e.symm ((e x)⁻¹)) (𝓝 0) (𝓝 0) := by
    have h := (e.continuousAt_symm h₁).tendsto.comp hinv
    rwa [show e.symm 1 = 0 by rw [← h₀, e.left_inv he]] at h
  refine ⟨e.source ∩ S ∩ W ∩ {x | (e x)⁻¹ ∈ e.target} ∩ {x | e.symm ((e x)⁻¹) ∈ S},
    inter_mem (inter_mem (inter_mem (inter_mem (e.open_source.mem_nhds he) hs) hw)
      (hinv (e.open_target.mem_nhds h₁))) (hback hs), fun _ h => h.1.1.1.1, ?_⟩
  intro t B hB x hx
  obtain ⟨⟨⟨⟨hxe, hxs⟩, hxw⟩, hxt⟩, hxi⟩ := hx
  have hxy (y : Y) (hy : y ∈ B) : x + y ∈ S ∩ e.source :=
    hW (a := (x, y)) ⟨hxw, (hB hy).1.1.2⟩
  refine ⟨Set.image_subset_iff.mpr fun y hy => (hxy y hy).2, Set.Subset.antisymm ?_ ?_⟩
  · rintro _ ⟨y, hy, rfl⟩
    let u := e.symm ((e x)⁻¹)
    have hu : e u = (e x)⁻¹ := e.right_inv hxt
    have hz : law e (u, x) = 0 := by
      change e.symm (e u * e x) = 0
      rw [hu, inv_mul_cancel, ← h₀, e.left_inv he]
    have hdif := hdiff u (x + y) x hxi (hxy y hy).1 hxs t (by simpa using hy)
    rw [hz, sub_zero] at hdif
    refine ⟨_, hdif, ?_⟩
    have hmul : e (law e (u, x + y)) = e u * e (x + y) :=
      (hsub (a := (u, x + y)) ⟨hxi, (hxy y hy).1⟩).2
    change e x * e (law e (u, x + y)) = e (x + y)
    rw [hmul, hu, mul_inv_cancel_left]
  · rintro _ ⟨y, hy, rfl⟩
    have hys := (hB hy).1.1.1.2
    have hzero : law e (x, 0) = x := by
      change e.symm (e x * e 0) = x
      rw [h₀, mul_one, e.left_inv hxe]
    have hdif := hdiff x y 0 hxs hys (mem_of_mem_nhds hs) t (by simpa using hy)
    rw [hzero] at hdif
    refine ⟨_, hdif, ?_⟩
    change e (x + (law e (x, y) - x)) = e x * e y
    rw [add_sub_cancel]
    exact (hsub (a := (x, y)) ⟨hxs, hys⟩).2

end ExponentialFactor

open ExponentialFactor in
/-- Simultaneous coset comparison and ordered factorization for the exponential. -/
theorem exponentialFactor : ExponentialFactorStatement.{f,g,y,v} := by
  intro F _ _ _ A _ _ _ G _ _ _ Y _ _ _ i ρ e L q hi he h₀ hrep ho hc hq hL
  obtain ⟨hd, hm⟩ := derivative i ρ e hi he h₀ hrep
  obtain ⟨V, hv, hV, ht⟩ := translate he h₀ hd hm ho hc
  obtain ⟨W, hw, hf⟩ := factor he h₀ hd hm ho hc q hq hL
  refine ⟨V ∩ W, inter_mem hv hw, fun _ h => hV h.1, ?_⟩
  intro t B hb
  exact ⟨fun x hx => ht t (fun _ h => (hb h).1) x hx.1, hf t (fun _ h => (hb h).2)⟩

end Langlands.Endoscopy.Tempered
