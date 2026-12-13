import Langlands.Analysis.HolomorphicPolydiscTaylor
import Mathlib.Topology.Algebra.InfiniteSum.Module
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Batteries.Tactic.OpenPrivate

/-! # Finite-dimensional vector-valued Taylor series on a polydisc -/

noncomputable section

open Set
open scoped BigOperators

set_option autoImplicit false

namespace Langlands.Analysis

variable {ι E : Type*} [Fintype ι] [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- A Taylor series at the origin that sums absolutely at every point of the polydisc. -/
def HasAbsolutePolydiscTaylorSeries (R : ι → ℝ) (f : (ι → ℂ) → E) : Prop :=
  ∃ c : (ι → ℕ) → E, ∀ z, (∀ i, ‖z i‖ < R i) →
    HasSum (fun k : ι → ℕ => (∏ i, z i ^ k i) • c k) (f z) ∧
      Summable (fun k : ι → ℕ => ‖(∏ i, z i ^ k i) • c k‖)

section Parameters

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]

/-- The coefficients of the absolutely summable Taylor series in the
polydisc variables depend holomorphically on the parameters. -/
def HasHolomorphicParameterPolydiscTaylorSeries (U : Set X) (R : ι → ℝ)
    (f : X × (ι → ℂ) → E) : Prop :=
  ∃ c : (ι → ℕ) → X → E, (∀ k, DifferentiableOn ℂ (c k) U) ∧
    ∀ p ∈ U, ∀ z, (∀ i, ‖z i‖ < R i) →
      HasSum (fun k : ι → ℕ => (∏ i, z i ^ k i) • c k p) (f (p, z)) ∧
        Summable (fun k : ι → ℕ => ‖(∏ i, z i ^ k i) • c k p‖)

/-- A common summable bound for the norms of a family of terms on a parameter set. -/
def HasSummableMajorantOn {I P : Type*} (K : Set P) (t : I → P → E) : Prop :=
  ∃ b : I → ℝ, Summable b ∧ ∀ i p, p ∈ K → ‖t i p‖ ≤ b i

namespace HasSummableMajorantOn

variable {I P : Type*} {K : Set P} {t : I → P → E}

theorem smul (h : HasSummableMajorantOn K t) (a : ℂ) :
    HasSummableMajorantOn K (fun i p => a • t i p) := by
  obtain ⟨b, hb, ht⟩ := h
  exact ⟨_, hb.mul_left ‖a‖, fun i p hp => by
    rw [norm_smul]
    exact mul_le_mul_of_nonneg_left (ht i p hp) (norm_nonneg _)⟩

omit [NormedSpace ℂ E] in
theorem sum {J : Type*} (s : Finset J) {u : J → I → P → E}
    (h : ∀ j ∈ s, HasSummableMajorantOn K (u j)) :
    HasSummableMajorantOn K (fun i p => ∑ j ∈ s, u j i p) := by
  classical
  choose! b hb hu using h
  refine ⟨_, summable_sum (s := s) hb, fun i p hp => ?_⟩
  exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun j hj => hu j hj i p hp)

end HasSummableMajorantOn

/-- Taylor expansion with a summable majorant uniform over compact parameter sets
at each fixed polydisc point. -/
def HasNormallyConvergentPolydiscTaylorSeries (U : Set X) (R : ι → ℝ)
    (f : X × (ι → ℂ) → E) : Prop :=
  ∃ c : (ι → ℕ) → X → E, (∀ k, DifferentiableOn ℂ (c k) U) ∧
    (∀ p ∈ U, ∀ z, (∀ i, ‖z i‖ < R i) →
      HasSum (fun k : ι → ℕ => (∏ i, z i ^ k i) • c k p) (f (p, z)) ∧
        Summable (fun k : ι → ℕ => ‖(∏ i, z i ^ k i) • c k p‖)) ∧
    ∀ K ⊆ U, IsCompact K → ∀ z : ι → ℂ, (∀ i, ‖z i‖ < R i) →
      HasSummableMajorantOn K (fun k p => (∏ i, z i ^ k i) • c k p)

open Metric
open private norm_polydiscTaylorCoeff_le summable_fin_geometric exists_intermediate_radii
  from Langlands.Analysis.HolomorphicPolydiscTaylor

variable [FiniteDimensional ℂ X]

private theorem hasHolomorphicParameterPolydiscTaylorSeries_scalar
    {U : Set X} (hU : IsOpen U) {R : ι → ℝ} (hR : ∀ i, 0 < R i)
    {f : X × (ι → ℂ) → ℂ} (hf : DifferentiableOn ℂ f (U ×ˢ {z | ∀ i, ‖z i‖ < R i})) :
    HasNormallyConvergentPolydiscTaylorSeries U R f := by
  let e := Fintype.equivFin ι
  let L : (Fin (Fintype.card ι) → ℂ) →L[ℂ] (ι → ℂ) :=
    ContinuousLinearMap.pi fun i => ContinuousLinearMap.proj (e i)
  let r := R ∘ e.symm
  let ρ (i : Fin (Fintype.card ι)) := r i / 2
  let ek := e.arrowCongr (Equiv.refl ℕ)
  have hρ (i : Fin (Fintype.card ι)) : 0 < ρ i := half_pos (hR (e.symm i))
  have hρr (i : Fin (Fintype.card ι)) : ρ i < r i := half_lt_self (hR (e.symm i))
  have hmaps : MapsTo L (polydisc r) {z | ∀ i, ‖z i‖ < R i} := by
    intro u hu i
    have hi : ‖u (e i)‖ < r (e i) := hu (e i)
    simpa only [L, r, Function.comp_apply, ContinuousLinearMap.pi_apply,
      ContinuousLinearMap.proj_apply, Equiv.symm_apply_apply] using hi
  let g (q : X × (Fin (Fintype.card ι) → ℂ)) := f (q.1, L q.2)
  have hg : DifferentiableOn ℂ g (U ×ˢ polydisc r) :=
    hf.comp (differentiable_fst.prodMk
      (L.differentiable.comp differentiable_snd)).differentiableOn
      (fun _ hq => ⟨hq.1, hmaps hq.2⟩)
  let c (k : ι → ℕ) (p : X) := polydiscTaylorCoeff ρ (fun z => g (p, z)) (ek k)
  refine ⟨c, fun k => differentiableOn_polydiscTaylorCoeff_parameter hU hρ hρr hg (ek k),
    ?_, ?_⟩
  · intro p hp z hz
    have hdiff : DifferentiableOn ℂ (fun z => g (p, z)) (polydisc r) :=
      hg.comp ((differentiable_const p).prodMk differentiable_id).differentiableOn
        (fun _ hu => ⟨hp, hu⟩)
    let y := z ∘ e.symm
    have hy : y ∈ polydisc r := fun j => hz (e.symm j)
    have hLy : L y = z := by
      funext i
      simp only [L, y, ContinuousLinearMap.pi_apply, ContinuousLinearMap.proj_apply,
        Function.comp_apply, Equiv.symm_apply_apply]
    have hterm (k : ι → ℕ) :
        ((fun l => polydiscTaylorCoeff ρ (fun u => g (p, u)) l * ∏ j, y j ^ l j) ∘ ek) k =
          (∏ i, z i ^ k i) • c k p := by
      have hp : (∏ j, y j ^ (ek k) j) = ∏ i, z i ^ k i :=
        e.symm.prod_comp (fun i => z i ^ k i)
      simp only [Function.comp_apply, hp, c, smul_eq_mul, mul_comm]
    refine ⟨?_, ?_⟩
    · have hs := ek.hasSum_iff.mpr (hasSum_polydiscTaylorCoeff hρ hρr hdiff hy)
      rw [funext hterm] at hs
      simpa only [g, hLy] using hs
    · have hs := ek.summable_iff.mpr (summable_norm_polydiscTaylorCoeff hρ hρr hdiff hy)
      change Summable (fun k => ‖((fun l =>
        polydiscTaylorCoeff ρ (fun u => g (p, u)) l * ∏ j, y j ^ l j) ∘ ek) k‖) at hs
      simpa only [hterm] using hs
  · intro K hK hcompact z hz
    let y := z ∘ e.symm
    have hy : y ∈ polydisc r := fun j => hz (e.symm j)
    obtain ⟨σ, hyσ, hσr⟩ := exists_intermediate_radii hy
    have hσ (i) := lt_of_le_of_lt (norm_nonneg _) (hyσ i)
    let T := Set.univ.pi (fun i => sphere (0 : ℂ) (σ i))
    have hT : IsCompact T := isCompact_univ_pi fun _ => isCompact_sphere _ _
    have hsub : T ⊆ polydisc r := fun u hu i => by
      have h := hu i (mem_univ i)
      rw [mem_sphere, dist_zero_right] at h
      rw [h]
      exact hσr i
    obtain ⟨M, hM⟩ := (hcompact.prod hT).exists_bound_of_continuousOn
      (hg.continuousOn.mono (Set.prod_mono hK hsub))
    let q (i : Fin (Fintype.card ι)) := ‖y i‖ / σ i
    have hs := (summable_fin_geometric (q := q)
      (fun i => div_nonneg (norm_nonneg _) (hσ i).le)
      (fun i => (div_lt_one (hσ i)).mpr (hyσ i))).mul_left M
    refine ⟨_, ek.summable_iff.mpr hs, fun k p hp => ?_⟩
    have hdiff : DifferentiableOn ℂ (fun u => g (p, u)) (polydisc r) :=
      hg.comp ((differentiable_const p).prodMk differentiable_id).differentiableOn
        (fun _ hu => ⟨hK hp, hu⟩)
    have hprod : (∏ j, y j ^ (ek k) j) = ∏ i, z i ^ k i :=
      e.symm.prod_comp (fun i => z i ^ k i)
    dsimp only [c, Function.comp_apply]
    rw [← hprod, smul_eq_mul, mul_comm, polydiscTaylorCoeff_eq hρ hσ hρr hσr hdiff,
      norm_mul, Complex.norm_prod]
    simp only [norm_pow]
    calc
      _ ≤ (M / ∏ i, σ i ^ (ek k) i) * ∏ i, ‖y i‖ ^ (ek k) i := by
        apply mul_le_mul_of_nonneg_right _ (Finset.prod_nonneg fun _ _ => by positivity)
        apply norm_polydiscTaylorCoeff_le hσ
        intro u hu
        exact hM (p, u) ⟨hp, fun i _ => by simpa only [mem_sphere, dist_zero_right] using hu i⟩
      _ = _ := by
        simp only [q, div_pow, Finset.prod_div_distrib]
        rw [div_mul_eq_mul_div, mul_div_assoc]

/-- Joint holomorphy gives an absolutely summable Taylor series whose
vector-valued coefficients are holomorphic in the parameters. -/
theorem hasNormallyConvergentPolydiscTaylorSeries [FiniteDimensional ℂ E]
    {U : Set X} (hU : IsOpen U) {R : ι → ℝ} (hR : ∀ i, 0 < R i)
    {f : X × (ι → ℂ) → E} (hf : DifferentiableOn ℂ f (U ×ˢ {z | ∀ i, ‖z i‖ < R i})) :
    HasNormallyConvergentPolydiscTaylorSeries U R f := by
  let b := Module.finBasis ℂ E
  let L (j : Fin (Module.finrank ℂ E)) : E →L[ℂ] ℂ := (b.coord j).toContinuousLinearMap
  have hscalar (j : Fin (Module.finrank ℂ E)) :
      HasNormallyConvergentPolydiscTaylorSeries U R (L j ∘ f) :=
    hasHolomorphicParameterPolydiscTaylorSeries_scalar hU hR
      ((L j).differentiable.comp_differentiableOn hf)
  choose c hc hcs hmaj using hscalar
  let v (k : ι → ℕ) (p : X) := ∑ j, c j k p • b j
  refine ⟨v, fun k => DifferentiableOn.fun_sum (fun j _ => (hc j k).smul_const (b j)),
    ?_, ?_⟩
  · intro p hp z hz
    let t (j : Fin (Module.finrank ℂ E)) (k : ι → ℕ) := (∏ i, z i ^ k i) • c j k p
    have hterm (k : ι → ℕ) : (∏ i, z i ^ k i) • v k p = ∑ j, t j k • b j := by
      simp only [v, t, Finset.smul_sum, smul_smul, smul_eq_mul]
    have hsum (j : Fin (Module.finrank ℂ E)) :
        HasSum (fun k => t j k • b j) (L j (f (p, z)) • b j) :=
      (hcs j p hp z hz).1.smul_const (b j)
    have habs (j : Fin (Module.finrank ℂ E)) : Summable fun k => ‖t j k • b j‖ := by
      simpa only [t, norm_smul] using (hcs j p hp z hz).2.mul_right ‖b j‖
    refine ⟨?_, ?_⟩
    · have hs := hasSum_sum (s := Finset.univ) (fun j _ => hsum j)
      simpa only [hterm, L, LinearMap.coe_toContinuousLinearMap', b.coord_apply, b.sum_repr]
        using hs
    · simp only [hterm]
      exact (summable_sum (s := Finset.univ) fun j _ => habs j).of_nonneg_of_le
        (fun _ => norm_nonneg _) (fun _ => norm_sum_le _ _)
  · intro K hK hcompact z hz
    choose B hB hbound using fun j => hmaj j K hK hcompact z hz
    refine ⟨_, summable_sum (s := Finset.univ) (fun j _ => (hB j).mul_right ‖b j‖), ?_⟩
    intro k p hp
    simp only [v, Finset.smul_sum, ← smul_assoc]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
    rw [norm_smul]
    exact mul_le_mul_of_nonneg_right (hbound j k p hp) (norm_nonneg _)

/-- Joint holomorphy gives an absolutely summable Taylor series whose
vector-valued coefficients are holomorphic in the parameters. -/
theorem hasHolomorphicParameterPolydiscTaylorSeries [FiniteDimensional ℂ E]
    {U : Set X} (hU : IsOpen U) {R : ι → ℝ} (hR : ∀ i, 0 < R i)
    {f : X × (ι → ℂ) → E} (hf : DifferentiableOn ℂ f (U ×ˢ {z | ∀ i, ‖z i‖ < R i})) :
    HasHolomorphicParameterPolydiscTaylorSeries U R f := by
  obtain ⟨c, hc, hcs, _⟩ := hasNormallyConvergentPolydiscTaylorSeries hU hR hf
  exact ⟨c, hc, hcs⟩

end Parameters

/-- Holomorphic functions with finite-dimensional values have absolutely summable Taylor
series on the full polydisc. -/
theorem hasAbsolutePolydiscTaylorSeries [FiniteDimensional ℂ E] {R : ι → ℝ} (hR : ∀ i, 0 < R i)
    {f : (ι → ℂ) → E} (hf : DifferentiableOn ℂ f {z | ∀ i, ‖z i‖ < R i}) :
    HasAbsolutePolydiscTaylorSeries R f := by
  have hg : DifferentiableOn ℂ (fun q : ℂ × (ι → ℂ) => f q.2)
      ((univ : Set ℂ) ×ˢ {z | ∀ i, ‖z i‖ < R i}) :=
    hf.comp differentiable_snd.differentiableOn (fun _ hq => hq.2)
  obtain ⟨c, _, hc⟩ := hasHolomorphicParameterPolydiscTaylorSeries isOpen_univ hR hg
  exact ⟨fun k => c k 0, hc 0 (mem_univ _)⟩

end Langlands.Analysis
