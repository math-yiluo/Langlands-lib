import Langlands.Stabilization.Local.ShiftedPeriods
import Langlands.Stabilization.Local.EndoscopicPeriodsProof
import Langlands.Stabilization.Local.ShiftedCoefficientProof
import Langlands.Stabilization.Local.ConditionalComparisonProof

/-! # Haar means and period projection on shifted contours

The continuation on the target lattice comes from the descent of the coroot
denominator. Its coefficients on a deep contour are computed by comparing
normalized Haar integrals on the two real tori through a common integer
multiple of the source lattice inside the target, and by translating along
periods of the source lattice. -/

noncomputable section
open Classical Complex MeasureTheory

namespace Langlands.Stabilization.Local.EndoscopicSpectrum
open Spectral Schwartz LatticeDescent

universe u
variable {V : Type u} [AddCommGroup V] [Module ℝ V] {Λ Γ : AddSubgroup V}

/-! ### Parameters of contours -/

/-- The complex parameter `ν + i μ` of the contour shifted by `ν`. -/
private def param (ν μ : V →ₗ[ℝ] ℝ) := ofRealAm.toLinearMap.comp ν + imag μ

private theorem param_add (ν μ a : V →ₗ[ℝ] ℝ) : param ν (μ+a) = param ν μ + imag a := by
  rw [param, param, imag_add, add_assoc]

/-- The contour point of a class does not depend on the chosen representative. -/
private theorem contour_mk (Γ : AddSubgroup V) (ν μ : V →ₗ[ℝ] ℝ) :
    contour ν (QuotientAddGroup.mk μ : RealTorus Γ) = point Γ (param ν μ) := by
  let t : RealTorus Γ := QuotientAddGroup.mk μ
  have he : (QuotientAddGroup.mk t.out : RealTorus Γ) = QuotientAddGroup.mk μ := Quotient.out_eq t
  have h : t.out - μ ∈ periods Γ := QuotientAddGroup.eq_iff_sub_mem.mp he
  have hp := point_shift (param ν μ) h
  rw [← param_add, add_sub_cancel] at hp
  exact hp

/-! ### Regular functions and continuity on contours -/

open private continuous_regular_contour from
  Langlands.Stabilization.Local.ConditionalComparisonProof
open private continuous_rational_contour from
  Langlands.Stabilization.Local.ConditionalComparisonProof

/-- A regular function is continuous along every shifted contour. -/
theorem regular_contour (ν : V →ₗ[ℝ] ℝ) {f : Torus Γ → ℂ} (hf : f ∈ regular Γ) :
    Continuous (fun t => f (contour ν t)) := by
  exact continuous_regular_contour ν hf

/-- A function with a coroot denominator is continuous along every deep contour. -/
theorem rational_contour {w ν : V →ₗ[ℝ] ℝ} {L : List (↥Γ × ℂ)} {f g : Torus Γ → ℂ}
    (hg : g ∈ regular Γ) (he : ∀ z, denominator L z ≠ 0 → f z * denominator L z = g z)
    (hd : DeepShift w ν L) : Continuous (fun t => f (contour ν t)) := by
  exact continuous_rational_contour hg he hd

/-! ### Comparison of normalized Haar integrals -/

private theorem uniform_multiple (h : FullLattice Γ) (hm : Multiples Γ Λ) :
    ∃ n : ℕ, n ≠ 0 ∧ ∀ x : Γ, n • x.val ∈ Λ := by
  obtain ⟨r,b,rfl⟩ := h
  choose m hp hm using fun i : Fin r => hm ⟨b i, Submodule.subset_span (Set.mem_range_self i)⟩
  let n := ∏ i, m i
  refine ⟨n, (Finset.prod_pos fun i _ => hp i).ne', ?_⟩
  rintro ⟨x,hx⟩
  change x ∈ Submodule.span ℤ (Set.range b) at hx
  change n • x ∈ Λ
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨i,rfl⟩ := hx
    obtain ⟨a,ha⟩ := (Finset.dvd_prod_of_mem m (Finset.mem_univ i) : m i ∣ n)
    rw [show n = m i * a from ha, mul_comm, mul_smul]
    exact Λ.nsmul_mem (hm i) a
  | zero => rw [smul_zero]; exact Λ.zero_mem
  | add x y _ _ hx hy => rw [smul_add]; exact Λ.add_mem hx hy
  | smul k x _ hx => rw [smul_comm]; exact Λ.zsmul_mem hx k

/-- The map `[μ] ↦ [n μ]` between the real tori, for `n Γ ⊆ Λ`. -/
private def scaleMap {n : ℕ} (h : ∀ x : Γ, n • x.val ∈ Λ) : RealTorus Λ →+ RealTorus Γ :=
  QuotientAddGroup.lift (periods Λ)
    ((QuotientAddGroup.mk' (periods Γ)).comp (nsmulAddMonoidHom n)) (by
      intro μ hμ
      change (QuotientAddGroup.mk (n • μ) : RealTorus Γ) = 0
      apply (QuotientAddGroup.eq_zero_iff _).mpr
      intro x
      obtain ⟨a,ha⟩ := hμ ⟨_,h x⟩
      change μ (n • x.val) = _ at ha
      rw [map_nsmul] at ha
      exact ⟨a, ha⟩)

private theorem scale_mean (full : FullLattice Γ)
    (σ : Measure (RealTorus Λ)) [σ.IsAddHaarMeasure] [IsProbabilityMeasure σ]
    (τ : Measure (RealTorus Γ)) [τ.IsAddHaarMeasure] [IsProbabilityMeasure τ]
    {n : ℕ} (hn : n ≠ 0) (h : ∀ x : Γ, n • x.val ∈ Λ) {f : RealTorus Γ → ℂ}
    (hf : Continuous f) : (∫ t, f t ∂τ) = ∫ t, f (scaleMap h t) ∂σ := by
  have := full.compact
  have hc : Continuous (scaleMap h) := by
    apply (QuotientAddGroup.isQuotientMap_mk (periods Λ)).continuous_iff.mpr
    exact QuotientAddGroup.continuous_mk.comp (continuous_id.nsmul n)
  have hs : Function.Surjective (scaleMap h) := by
    intro t
    obtain ⟨μ,rfl⟩ := QuotientAddGroup.mk_surjective t
    refine ⟨QuotientAddGroup.mk ((n : ℝ)⁻¹ • μ), ?_⟩
    change (QuotientAddGroup.mk (n • ((n : ℝ)⁻¹ • μ)) : RealTorus Γ) = _
    rw [← Nat.cast_smul_eq_nsmul ℝ, smul_inv_smul₀ (Nat.cast_ne_zero.mpr hn)]
  have hp : MeasurePreserving (scaleMap h) σ τ := AddMonoidHom.measurePreserving hc hs (by simp)
  rw [← hp.map_eq, integral_map hp.measurable.aemeasurable hf.aestronglyMeasurable]

/-- Normalized Haar integrals of two continuous functions whose lifts to the
dual agree are equal. -/
private theorem compare_means (full : FullLattice Λ) (src : FullLattice Γ) (hm : Multiples Γ Λ)
    (σ : Measure (RealTorus Λ)) [σ.IsAddHaarMeasure] [IsProbabilityMeasure σ]
    (τ : Measure (RealTorus Γ)) [τ.IsAddHaarMeasure] [IsProbabilityMeasure τ]
    {F : RealTorus Λ → ℂ} {f : RealTorus Γ → ℂ} (hF : Continuous F) (hf : Continuous f)
    (eq : ∀ μ, F (QuotientAddGroup.mk μ) = f (QuotientAddGroup.mk μ)) :
    (∫ t, F t ∂σ) = ∫ t, f t ∂τ := by
  obtain ⟨n,hn,h⟩ := uniform_multiple src hm
  have h' : ∀ x : Λ, n • x.val ∈ Λ := fun x => Λ.nsmul_mem x.property n
  rw [scale_mean full σ σ hn h' hF, scale_mean src σ τ hn h hf]
  apply integral_congr_ae
  filter_upwards with t
  obtain ⟨μ,rfl⟩ := QuotientAddGroup.mk_surjective t
  exact eq (n • μ)

/-! ### Coefficients of the projection -/

/-- On the intersection, the projected integrand descends to the source torus
with the source coefficient as its mean. -/
private theorem project_mean (src : FullLattice Γ)
    (τ : Measure (RealTorus Γ)) [τ.IsAddHaarMeasure] [IsProbabilityMeasure τ]
    (qs : List (Step Λ)) (ν : V →ₗ[ℝ] ℝ) {f : Torus Γ → ℂ}
    (hf : Continuous (fun t => f (contour ν t))) (x : Λ) (hx : x.val ∈ Γ) :
    ∃ g : RealTorus Γ → ℂ, Continuous g ∧
      (∀ μ, g (QuotientAddGroup.mk μ) = project qs (lift f) (param ν μ) *
        monomial (-x) (point Λ (param ν μ))) ∧
      (∫ t, g t ∂τ) = shifted τ ν f ⟨x.val,hx⟩ := by
  have := src.compact
  induction qs with
  | nil =>
    let y : Γ := ⟨x.val,hx⟩
    refine ⟨_, hf.mul (regular_contour ν (show monomial (-y) ∈ regular Γ from
      Algebra.subset_adjoin ⟨-y,rfl⟩)), fun μ => ?_, rfl⟩
    simp only [Pi.mul_apply, contour_mk]
    rfl
  | cons q qs ih =>
    obtain ⟨g,hg,eq,hi⟩ := ih
    let a : RealTorus Γ := QuotientAddGroup.mk q.μ
    have ht : Continuous (fun t => g (a+t)) :=
      hg.comp (continuous_const_add a)
    have hs : Continuous (fun t => q.c * g t) := continuous_const.mul hg
    refine ⟨fun t => (g (a+t) - q.c * g t) / (1 - q.c), (ht.sub hs).div_const _, ?_, ?_⟩
    · intro μ
      dsimp only
      rw [add_comm a]
      change (g (QuotientAddGroup.mk (μ + q.μ)) - _) / _ = _
      rw [eq, eq, param_add, point_shift _ q.mem, project]
      ring
    · rw [integral_div, integral_sub (ht.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
          (hs.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)),
          integral_add_left_eq_self g a, integral_const_mul, hi,
          div_eq_iff (sub_ne_zero.mpr (Ne.symm q.ne))]
      ring

/-- The projection keeps all periods of the source lattice. -/
private theorem project_period (qs : List (Step Λ)) (f : Torus Γ → ℂ)
    {a : V →ₗ[ℝ] ℝ} (ha : a ∈ periods Γ) (l : V →ₗ[ℝ] ℂ) :
    project qs (lift f) (l + imag a) = project qs (lift f) l := by
  induction qs generalizing l with
  | nil => simp only [project, LatticeDescent.lift, point_shift _ ha]
  | cons q qs ih =>
    simp only [project]
    rw [add_right_comm l (imag a), ih, ih]

/-- Off the source lattice the coefficients of the continuation vanish. -/
private theorem shifted_outside (src : FullLattice Γ)
    (σ : Measure (RealTorus Λ)) [σ.IsAddHaarMeasure] (qs : List (Step Λ))
    (ν : V →ₗ[ℝ] ℝ) {F : Torus Λ → ℂ} {f : Torus Γ → ℂ}
    (eq : ∀ μ, F (point Λ (param ν μ)) = project qs (lift f) (param ν μ))
    (x : Λ) (hx : x.val ∉ Γ) : shifted σ ν F x = 0 := by
  obtain ⟨a,ha,hn⟩ := separate src (show (-x).val ∉ Γ from fun h => hx (Γ.neg_mem_iff.mp h))
  let g := fun t : RealTorus Λ => F (contour ν t) * monomial (-x) (contour ν t)
  let c := exp (imag a (-x).val)
  have he (t : RealTorus Λ) : g (QuotientAddGroup.mk a + t) = c * g t := by
    obtain ⟨μ,rfl⟩ := QuotientAddGroup.mk_surjective t
    rw [add_comm]
    change g (QuotientAddGroup.mk (μ + a)) = _
    simp only [g, contour_mk, eq]
    rw [param_add, project_period qs f ha]
    have hm : monomial (-x) (point Λ (param ν μ + imag a)) =
        monomial (-x) (point Λ (param ν μ)) * c := exp_add _ _
    rw [hm]
    ring
  have h := integral_add_left_eq_self (μ := σ) g (QuotientAddGroup.mk a)
  simp only [he, integral_const_mul] at h
  exact (mul_eq_zero.mp (show (c - 1) * (∫ t, g t ∂σ) = 0 by
    rw [sub_mul, one_mul, h, sub_self])).resolve_left (sub_ne_zero.mpr hn)

/-- Shifted coefficients of a common imaginary spectrum on the two height lattices. -/
theorem shiftedPeriods : ShiftedPeriodsStatement.{u} := by
  intro V _ _ Λ Γ full src hm κ coroot L f b rays hf hb
  obtain ⟨K,hK,hd,_,qs,g,hg,hq⟩ := latticeDescent full hm coroot L f rays hf
  have he (t : RealTorus Λ) (ht : denominator K (contour 0 t) ≠ 0) :
      b t * denominator K (contour 0 t) = g (contour 0 t) := by
    obtain ⟨μ,rfl⟩ := QuotientAddGroup.mk_surjective t
    rw [contour_zero_mk] at ht ⊢
    rw [← project_imag hb qs μ]
    exact hq _ ht
  obtain ⟨F,hF,heF⟩ := interpolate b he
  refine ⟨K,F,hK,hF,⟨g,hg,heF⟩,hd,?_⟩
  intro σ _ _ τ _ _ w ν hν x
  have eq (μ) : F (point Λ (param ν μ)) = project qs (lift f) (param ν μ) := by
    have hn := hν.nonzero (QuotientAddGroup.mk μ)
    rw [contour_mk] at hn
    exact mul_right_cancel₀ hn ((heF _ hn).trans (hq _ hn).symm)
  split_ifs with hx
  · obtain ⟨p,hp,hep⟩ := hf
    obtain ⟨G,hG,eG,iG⟩ := project_mean src τ qs ν (rational_contour hp hep (hd w ν hν)) x hx
    rw [← iG, shifted]
    refine compare_means full src hm σ τ ((rational_contour hg heF hν).mul
      (regular_contour ν (show monomial (-x) ∈ regular Λ from Algebra.subset_adjoin ⟨-x,rfl⟩))) hG ?_
    intro μ
    simp only [contour_mk, eq, eG]
  exact shifted_outside src σ qs ν eq x hx

end Langlands.Stabilization.Local.EndoscopicSpectrum
