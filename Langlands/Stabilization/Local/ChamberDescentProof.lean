import Langlands.Stabilization.Local.ChamberDescent
import Langlands.Stabilization.Local.ChamberInversionProof

/-! # Moving contours and collecting chambers along a subarrangement

Along a ray of shifts in chosen chamber directions the chamber sum is eventually
equal to its value at any admissible family of shifts. For a subarrangement the
shift of a smaller chamber is admissible for every ambient chamber above it, so
the chamber sum for the restricted weights agrees with the ambient one, and a
finite linear identity between the functions passes to the limits. -/

noncomputable section
open Classical Complex MeasureTheory Filter
open scoped RealInnerProductSpace Topology

namespace Langlands.Stabilization.Local
universe u v

namespace Spectral

variable {V : Type u} [AddCommGroup V] [Module ℝ V] {Λ : AddSubgroup V}

private theorem continuous_regular_on_contour (ν : V →ₗ[ℝ] ℝ) {f : Torus Λ → ℂ}
    (h : f ∈ regular Λ) : Continuous fun t => f (contour ν t) := by
  unfold regular at h
  induction h using Algebra.adjoin_induction with
  | mem _ hx =>
    obtain ⟨x,rfl⟩ := hx
    change Continuous fun t => monomial x (contour ν t)
    simp only [contour_monomial]
    exact continuous_const.mul (phase_continuous x)
  | algebraMap => exact continuous_const
  | add _ _ _ _ h g => exact h.add g
  | mul _ _ _ _ h g => exact h.mul g

/-- At an admissible shift, every coefficient of a function whose denominator is
cleared by binomial factors is integrable on the imaginary torus. -/
theorem ClearsAt.integrable {φ : AffineTorus Λ → ℂ} {y : Λ} {L : List (↥Λ × ℂ)}
    (hφ : ClearsAt φ y (denominator L)) (hΛ : FullLattice Λ)
    (σ : Measure (RealTorus Λ)) [σ.IsAddHaarMeasure] [IsProbabilityMeasure σ]
    {w ν : V →ₗ[ℝ] ℝ} (hd : DeepShift w ν L) (x : Λ) :
    Integrable (fun t => coefficient φ x (contour ν t)) σ := by
  have := hΛ.compact
  obtain ⟨_, hden, _, g, hg, he⟩ := hφ
  have hm (a : Λ) : Continuous fun t => monomial a (contour ν t) := by
    simp only [contour_monomial]
    exact continuous_const.mul (phase_continuous a)
  have hn (a : Λ) (t : RealTorus Λ) : monomial a (contour ν t) ≠ 0 := exp_ne_zero _
  have hc : Continuous fun t => coefficient φ y (contour ν t) := by
    refine ((continuous_regular_on_contour ν hg).div
      (continuous_regular_on_contour ν hden) hd.nonzero).congr ?_
    intro t
    exact (div_eq_iff (hd.nonzero t)).mpr (he _ (hd.nonzero t)).symm
  have hx : Continuous fun t => coefficient φ x (contour ν t) := by
    refine ((hc.mul (hm y)).div (hm x) (hn x)).congr ?_
    intro t
    simp only [Pi.div_apply, Pi.mul_apply, coefficient, stripped, Units.val_one, one_mul,
      div_mul_cancel₀ _ (hn y t)]
  exact hx.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

end Spectral

namespace Chamber
open Spectral GMFamily

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {R S : Finset E} {a : Submodule ℝ E} {Λ : AddSubgroup a}
  {L : List (↥Λ × ℂ)} {φ : AffineTorus Λ → ℂ} {y : Λ}

private theorem rays_mono (sub : S ⊆ R)
    (hL : OnCorootRays (fun r : S => restrictedRoot a r) L) :
    OnCorootRays (fun r : R => restrictedRoot a r) L := by
  intro p hp
  obtain ⟨hne, r, h⟩ := hL p hp
  exact ⟨hne, ⟨r, sub r.property⟩, h⟩

/-- A shift admissible for a direction of `P ∩ S` on a list of coroot factors
of `S` is admissible for a direction of `P`. -/
private theorem lift_deep (sub : S ⊆ R) (neg : ∀ r ∈ S, -r ∈ S)
    (hL : OnCorootRays (fun r : S => restrictedRoot a r) L)
    {P : parabolics R a} {w v ν : a →ₗ[ℝ] ℝ} (hw : Direction P w)
    (hv : Direction (restrictChamber sub P) v) (hd : DeepShift v ν L) :
    DeepShift w ν L := by
  intro p hp
  obtain ⟨hne, ⟨r, hr⟩, s, hs, he⟩ := hL p hp
  change (p.1 : a) = s • restrictedRoot a r at he
  have hr' : restrictedRoot a r ≠ 0 := by
    intro h
    exact hne (Subtype.ext (by rw [he,h,smul_zero]; rfl))
  obtain ⟨q,hq,hP⟩ := mem_parabolics_iff.mp P.property
  have same : (0 < w p.1 ∧ 0 < v p.1) ∨ (w p.1 < 0 ∧ v p.1 < 0) := by
    rw [he, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
    rcases (hq.2 r (sub hr) hr').lt_or_gt with hn|hp'
    · have h : -r ∈ P.val := by
        rw [hP, mem_posSet, inner_neg_left]
        exact ⟨sub (neg r hr), neg_pos.mpr hn⟩
      have hw' := hw.1 _ h
      have hv' := hv.1 (-r) (Finset.mem_inter.mpr ⟨h, neg r hr⟩)
      unfold restrictedRoot at hw' hv' ⊢
      rw [map_neg, map_neg, neg_pos] at hw' hv'
      exact Or.inr ⟨mul_neg_of_pos_of_neg hs hw', mul_neg_of_pos_of_neg hs hv'⟩
    · have h : r ∈ P.val := by rw [hP, mem_posSet]; exact ⟨sub hr, hp'⟩
      exact Or.inl ⟨mul_pos hs (hw.1 _ h), mul_pos hs (hv.1 r (Finset.mem_inter.mpr ⟨h,hr⟩))⟩
  rcases hd p hp with hc|⟨h,h'⟩|⟨h,h'⟩
  · exact Or.inl hc
  · exact Or.inr (Or.inl ⟨(same.resolve_right fun e => h.not_ge e.2.le).1, h'⟩)
  · exact Or.inr (Or.inr ⟨(same.resolve_left fun e => h.not_ge e.2.le).1, h'⟩)

variable (σ : Measure (RealTorus Λ)) [σ.IsAddHaarMeasure] [IsProbabilityMeasure σ]
  (ω : parabolics R a → a → ℝ) {w ν : parabolics R a → (a →ₗ[ℝ] ℝ)}

/-- For admissible shifts, the chamber sum of a subarrangement with the
restricted weights equals the ambient chamber sum. -/
theorem chamberSum_restrict (sub : S ⊆ R) (neg : ∀ r ∈ S, -r ∈ S)
    (hΛ : FullLattice Λ) (hL : OnCorootRays (fun r : S => restrictedRoot a r) L)
    (hφ : ClearsAt φ y (denominator L)) (hw : ∀ P, Direction P (w P))
    (hd : ∀ P, DeepShift (w P) (ν P) L)
    {v ν' : parabolics S a → (a →ₗ[ℝ] ℝ)} (hv : ∀ Q, Direction Q (v Q))
    (hd' : ∀ Q, DeepShift (v Q) (ν' Q) L) :
    chamberSum σ ω ν φ = chamberSum σ (restrictWeights sub ω) ν' φ := by
  unfold chamberSum
  apply congrArg finsum
  funext x
  simp only [summand, restrictWeights, ofReal_sum, Finset.sum_mul]
  rw [Finset.sum_comm (s := Finset.univ (α := parabolics S a))]
  refine Finset.sum_congr rfl fun P _ => ?_
  rw [Finset.sum_eq_single (restrictChamber sub P)]
  · rw [ite_eq_left rfl]
    have h := lift_deep sub neg hL (hw P) (hv _) (hd' _)
    exact congrArg ((ω P x : ℂ) * ·)
      (congrFun ((shiftedCoefficient Λ hΛ σ _ _ _ _ (hd P) h).2.2 φ y hφ).1 x)
  · intro Q _ hQ
    simp [Ne.symm hQ]
  · simp

private theorem lim_eq_of_eventual {F : ℝ → ℂ} {c : ℂ}
    (h : ∀ᶠ t in atTop, F t = c) : limUnder atTop F = c :=
  (show Tendsto F atTop (𝓝 c) from
    tendsto_const_nhds.congr' (h.mono fun _ he => he.symm)).limUnder_eq

private theorem deep_all (neg : ∀ r ∈ R, -r ∈ R) (hw : ∀ P, Direction P (w P))
    (hL : OnCorootRays (fun r : R => restrictedRoot a r) L) :
    ∀ᶠ t : ℝ in atTop, ∀ P, DeepShift (w P) (t • w P) L :=
  eventually_all.mpr fun P => ((chamberInversion a neg).2 L hL).1 P _ (hw P)

/-- The limit along the ray of shifts equals the chamber sum at any admissible
family of shifts. -/
theorem chamberLimit_eq (neg : ∀ r ∈ R, -r ∈ R) (hΛ : FullLattice Λ)
    (hω : IsPartition ω) (hw : ∀ P, Direction P (w P))
    (hL : OnCorootRays (fun r : R => restrictedRoot a r) L)
    (hφ : ClearsAt φ y (denominator L)) (hd : ∀ P, DeepShift (w P) (ν P) L) :
    chamberLimit σ ω w φ = chamberSum σ ω ν φ := by
  apply lim_eq_of_eventual
  filter_upwards [deep_all neg hw hL] with t ht
  exact (((chamberInversion a neg).2 L hL).2 σ ω w (fun P => t • w P) ν φ y
    hΛ hω hw ht hd hφ).2.2

private theorem restrict_limit (sub : S ⊆ R) (neg : ∀ r ∈ S, -r ∈ S)
    (hΛ : FullLattice Λ) (hL : OnCorootRays (fun r : S => restrictedRoot a r) L)
    (hφ : ClearsAt φ y (denominator L)) (hw : ∀ P, Direction P (w P))
    (hd : ∀ P, DeepShift (w P) (ν P) L)
    {v : parabolics S a → (a →ₗ[ℝ] ℝ)} (hv : ∀ Q, Direction Q (v Q)) :
    chamberSum σ ω ν φ = chamberLimit σ (restrictWeights sub ω) v φ := by
  symm
  apply lim_eq_of_eventual
  filter_upwards [deep_all neg hv hL] with t ht
  exact (chamberSum_restrict σ ω sub neg hΛ hL hφ hw hd (ν' := fun Q => t • v Q) hv ht).symm

variable {ι : Type v} [Fintype ι] {ψ : ι → AffineTorus Λ → ℂ} {d : ι → ℂ}
    {b : ι → Λ} {D : ι → List (↥Λ × ℂ)}

private theorem summand_linear (hΛ : FullLattice Λ)
    (hψ : ∀ i, ClearsAt (ψ i) (b i) (denominator (D i)))
    (hd : ∀ i P, DeepShift (w P) (ν P) (D i))
    (he : ∀ z : Torus Λ, (∀ i, denominator (D i) z ≠ 0) →
      φ (z, 1) = ∑ i, d i * ψ i (z, 1)) (x : Λ) (P : parabolics R a) :
    summand σ ω ν φ x P = ∑ i, d i * summand σ ω ν (ψ i) x P := by
  have h (t : RealTorus Λ) :
      coefficient φ x (contour (ν P) t) = ∑ i, d i * coefficient (ψ i) x (contour (ν P) t) := by
    simp only [coefficient, stripped, he _ (fun i => (hd i P).nonzero t), Finset.sum_div,
      mul_div_assoc]
  unfold summand
  simp only [h]
  rw [integral_finsetSum _ (fun i _ => ((hψ i).integrable hΛ σ (hd i P) x).const_mul (d i)),
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_const_mul, mul_left_comm]

private theorem finite_sum_support (neg : ∀ r ∈ R, -r ∈ R) (hΛ : FullLattice Λ)
    (hω : IsPartition ω) (hw : ∀ P, Direction P (w P))
    (hL : OnCorootRays (fun r : R => restrictedRoot a r) L)
    (hφ : ClearsAt φ y (denominator L)) (hd : ∀ P, DeepShift (w P) (ν P) L) (c : ℂ) :
    Function.HasFiniteSupport (fun x => c * ∑ P, summand σ ω ν φ x P) := by
  have hf := (((chamberInversion a neg).2 L hL).2 σ ω w ν ν φ y hΛ hω hw hd hd hφ).1
  apply hf.subset
  intro x hx
  by_contra hn
  have hz (P) : summand σ ω ν φ x P = 0 := by_contra fun hp => hn ⟨P,hp⟩
  exact hx (by simp only [hz,Finset.sum_const_zero,mul_zero])

/-- Proof of `ChamberDescentStatement`. -/
theorem chamberDescent : ChamberDescentStatement.{u,v} := by
  intro E _ _ _ R a Λ σ _ _ ω w neg hΛ hω hw
  constructor
  · intro φ y L hL hφ
    constructor
    · filter_upwards [deep_all neg hw hL] with t ht
      exact (chamberLimit_eq σ ω neg hΛ hω hw hL hφ (ν := fun P => t • w P) ht).symm
    · exact fun _ hd => chamberLimit_eq σ ω neg hΛ hω hw hL hφ hd
  intro ι _ S sub v φ ψ d y L hneg hv hL hψ he
  have ha := fun i => rays_mono (sub i) (hL i)
  have ht : ∀ᶠ t : ℝ in atTop, ∀ i P, DeepShift (w P) (t • w P) (L i) :=
    eventually_all.mpr fun i => deep_all neg hw (ha i)
  apply lim_eq_of_eventual
  filter_upwards [ht] with t hd
  let ν := fun P => t • w P
  have h (x : Λ) : (∑ P, summand σ ω ν φ x P) = ∑ i, d i * ∑ P, summand σ ω ν (ψ i) x P := by
    simp only [summand_linear σ ω (ν := ν) hΛ hψ hd he, Finset.mul_sum]
    exact Finset.sum_comm
  change chamberSum σ ω ν φ = _
  unfold chamberSum
  simp only [h]
  rw [finsum_sum_comm _ _ (fun i _ =>
    finite_sum_support σ ω neg hΛ hω hw (ha i) (hψ i) (ν := ν) (hd i) (d i))]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← mul_finsum]
  exact congrArg (d i * ·)
    (restrict_limit σ ω (sub i) (hneg i) hΛ (hL i) (hψ i) hw (ν := ν) (hd i) (hv i))

end Chamber
end Langlands.Stabilization.Local
