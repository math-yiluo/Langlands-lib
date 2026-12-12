import Langlands.Analysis.SeveralComplex.Hartogs.TaylorCoefficients
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Topology.Algebra.Module.Equiv.Pi

/-! # Taylor expansion on a polydisc -/

noncomputable section

open Set Metric
open scoped BigOperators

set_option autoImplicit false

namespace Langlands.Analysis

variable {n : ℕ}

/-- The polydisc centered at zero with the specified radii. -/
def polydisc (R : Fin n → ℝ) : Set (Fin n → ℂ) :=
  {z | ∀ i, ‖z i‖ < R i}

theorem isOpen_polydisc (R : Fin n → ℝ) : IsOpen (polydisc R) := by
  have h : polydisc R = ⋂ i, {z : Fin n → ℂ | ‖z i‖ < R i} := by
    ext z
    simp only [polydisc, mem_ofPred_eq, mem_iInter]
  rw [h]
  exact isOpen_iInter_of_finite fun i => isOpen_lt (continuous_apply i).norm continuous_const

private def firstTaylorCoeff (ρ : ℝ) (f : (Fin (n + 1) → ℂ) → ℂ) (k : ℕ) :
    (Fin n → ℂ) → ℂ :=
  SeveralComplex.taylorCoeff (fun p => f (Fin.cons p.2 p.1)) 0 ρ k

/-- The Taylor coefficient at the origin given by successive Cauchy integrals. -/
def polydiscTaylorCoeff : {n : ℕ} → (Fin n → ℝ) → ((Fin n → ℂ) → ℂ) → (Fin n → ℕ) → ℂ
  | 0, _, f, _ => f 0
  | _n + 1, ρ, f, k => polydiscTaylorCoeff (Fin.tail ρ)
      (firstTaylorCoeff (ρ 0) f (k 0)) (Fin.tail k)

private theorem mem_polydisc_cons {R : Fin (n + 1) → ℝ} {w : ℂ} {z : Fin n → ℂ}
    (hw : w ∈ ball 0 (R 0)) (hz : z ∈ polydisc (Fin.tail R)) :
    Fin.cons w z ∈ polydisc R := by
  intro i
  refine Fin.cases ?_ (fun j => ?_) i
  · simpa only [Fin.cons_zero, mem_ball, dist_zero_right] using hw
  · simpa only [Fin.cons_succ, Fin.tail] using hz j

private theorem norm_polydiscTaylorCoeff_le {ρ : Fin n → ℝ} (hρ : ∀ i, 0 < ρ i)
    {f : (Fin n → ℂ) → ℂ} {M : ℝ}
    (hM : ∀ z : Fin n → ℂ, (∀ i, ‖z i‖ = ρ i) → ‖f z‖ ≤ M) (k : Fin n → ℕ) :
    ‖polydiscTaylorCoeff ρ f k‖ ≤ M / ∏ i, ρ i ^ k i := by
  induction n generalizing M with
  | zero =>
    simpa [polydiscTaylorCoeff] using hM 0 (fun i => Fin.elim0 i)
  | succ n ih =>
    rw [polydiscTaylorCoeff, Fin.prod_univ_succ, ← div_div]
    apply ih (fun i => hρ i.succ)
    intro z hz
    apply SeveralComplex.norm_taylorCoeff_le (hρ 0) _ (k 0)
    intro w hw
    apply hM (Fin.cons w z)
    intro i
    refine Fin.cases ?_ (fun j => ?_) i
    · simpa only [Fin.cons_zero, mem_sphere, dist_zero_right] using hw
    · simpa only [Fin.cons_succ, Fin.tail] using hz j

private theorem summable_fin_geometric {q : Fin n → ℝ} (hq : ∀ i, 0 ≤ q i) (h₁ : ∀ i, q i < 1) :
    Summable fun k : Fin n → ℕ => ∏ i, q i ^ k i := by
  induction n with
  | zero => exact (hasSum_fintype _).summable
  | succ n ih =>
    refine (Fin.consEquiv (fun _ : Fin (n + 1) => ℕ)).summable_iff.mp ?_
    change Summable fun k : ℕ × (Fin n → ℕ) =>
      ∏ i : Fin (n + 1), q i ^ Fin.cons (α := fun _ : Fin (n + 1) => ℕ) k.1 k.2 i
    simpa only [Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ] using
      (summable_geometric_of_lt_one (hq 0) (h₁ 0)).mul_of_nonneg
      (ih (fun i => hq i.succ) (fun i => h₁ i.succ)) (fun k => pow_nonneg (hq 0) k)
      (fun _ => Finset.prod_nonneg fun i _ => pow_nonneg (hq i.succ) _)

private theorem summable_norm_polydiscTaylorCoeff_of_mem_smaller {ρ R : Fin n → ℝ}
    (hρ : ∀ i, 0 < ρ i) (hρR : ∀ i, ρ i < R i) {f : (Fin n → ℂ) → ℂ}
    (hf : DifferentiableOn ℂ f (polydisc R)) {z : Fin n → ℂ} (hz : z ∈ polydisc ρ) :
    Summable fun k : Fin n → ℕ => ‖polydiscTaylorCoeff ρ f k * ∏ i, z i ^ k i‖ := by
  let T := Set.univ.pi (fun i => sphere (0 : ℂ) (ρ i))
  have hT : IsCompact T := isCompact_univ_pi fun _ => isCompact_sphere _ _
  have hmem {y : Fin n → ℂ} (hy : ∀ i, ‖y i‖ = ρ i) : y ∈ T := by
    intro i _
    simpa only [mem_sphere, dist_zero_right] using hy i
  have hsub : T ⊆ polydisc R := fun y hy i => by
    have h := hy i (mem_univ i)
    rw [mem_sphere, dist_zero_right] at h
    rw [h]
    exact hρR i
  obtain ⟨M, hM⟩ := hT.exists_bound_of_continuousOn (hf.continuousOn.mono hsub)
  let q (i : Fin n) := ‖z i‖ / ρ i
  have hs := (summable_fin_geometric (q := q)
    (fun i => div_nonneg (norm_nonneg _) (hρ i).le)
    (fun i => (div_lt_one (hρ i)).mpr (hz i))).mul_left M
  refine hs.of_nonneg_of_le (fun _ => norm_nonneg _) fun k => ?_
  rw [norm_mul, Complex.norm_prod]
  simp only [norm_pow]
  calc
    _ ≤ (M / ∏ i, ρ i ^ k i) * ∏ i, ‖z i‖ ^ k i :=
      mul_le_mul_of_nonneg_right (norm_polydiscTaylorCoeff_le hρ (fun y hy => hM y (hmem hy)) k)
        (Finset.prod_nonneg fun _ _ => by positivity)
    _ = _ := by
      simp only [q, div_pow, Finset.prod_div_distrib]
      rw [div_mul_eq_mul_div, mul_div_assoc]

private def finConsLinear : ((Fin n → ℂ) × ℂ) →L[ℂ] (Fin (n + 1) → ℂ) :=
  (ContinuousLinearMap.snd ℂ _ _).finCons (M := fun _ : Fin (n + 1) => ℂ)
    (ContinuousLinearMap.fst ℂ _ _)

/-- The iterated Cauchy coefficients of a jointly holomorphic function
are holomorphic in the parameters. -/
theorem differentiableOn_polydiscTaylorCoeff_parameter
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] [FiniteDimensional ℂ X]
    {U : Set X} (hU : IsOpen U) {ρ R : Fin n → ℝ} (hρ : ∀ i, 0 < ρ i)
    (hρR : ∀ i, ρ i < R i) {f : X × (Fin n → ℂ) → ℂ}
    (hf : DifferentiableOn ℂ f (U ×ˢ polydisc R)) (k : Fin n → ℕ) :
    DifferentiableOn ℂ (fun p => polydiscTaylorCoeff ρ (fun z => f (p, z)) k) U := by
  induction n with
  | zero =>
    exact hf.comp (differentiable_id.prodMk (differentiable_const 0)).differentiableOn
      (fun p hp => ⟨hp, fun i => Fin.elim0 i⟩)
  | succ n ih =>
    let g (q : (X × (Fin n → ℂ)) × ℂ) := f (q.1.1, Fin.cons q.2 q.1.2)
    have hmap : Differentiable ℂ (fun q : (X × (Fin n → ℂ)) × ℂ =>
        (q.1.1, finConsLinear (q.1.2, q.2))) :=
      (differentiable_fst.comp differentiable_fst).prodMk
        (finConsLinear.differentiable.comp
          ((differentiable_snd.comp differentiable_fst).prodMk differentiable_snd))
    have hg : DifferentiableOn ℂ g ((U ×ˢ polydisc (Fin.tail R)) ×ˢ ball 0 (R 0)) :=
      hf.comp hmap.differentiableOn
        (fun _ hq => ⟨hq.1.1, mem_polydisc_cons hq.2 hq.1.2⟩)
    have ht := SeveralComplex.differentiableOn_taylorCoeff
      (hU.prod (isOpen_polydisc (Fin.tail R))) (hρ 0) (hρR 0) (hρR 0)
      (f := g) (fun w hw => hg.comp
        (differentiable_id.prodMk (differentiable_const w)).differentiableOn
        (fun _ hq => ⟨hq, hw⟩)) hg.continuousOn (k 0)
    exact ih (fun i => hρ i.succ) (fun i => hρR i.succ) ht (Fin.tail k)

private theorem differentiableOn_firstTaylorCoeff {ρ R : Fin (n + 1) → ℝ}
    (hρ : 0 < ρ 0) (hρR : ρ 0 < R 0)
    {f : (Fin (n + 1) → ℂ) → ℂ} (hf : DifferentiableOn ℂ f (polydisc R)) (k : ℕ) :
    DifferentiableOn ℂ (firstTaylorCoeff (ρ 0) f k) (polydisc (Fin.tail R)) := by
  have hcomp : DifferentiableOn ℂ (fun p : (Fin n → ℂ) × ℂ => f (Fin.cons p.2 p.1))
      (polydisc (Fin.tail R) ×ˢ ball 0 (R 0)) :=
    hf.comp finConsLinear.differentiable.differentiableOn
      (fun _ hp => mem_polydisc_cons hp.2 hp.1)
  refine SeveralComplex.differentiableOn_taylorCoeff (isOpen_polydisc _) hρ hρR hρR
    (fun w hw => ?_) hcomp.continuousOn k
  exact hcomp.comp (differentiable_id.prodMk (differentiable_const w)).differentiableOn
    (fun _ hz => ⟨hz, hw⟩)

private theorem differentiableOn_polydiscSlice {R : Fin (n + 1) → ℝ}
    {f : (Fin (n + 1) → ℂ) → ℂ} (hf : DifferentiableOn ℂ f (polydisc R))
    {z : Fin n → ℂ} (hz : z ∈ polydisc (Fin.tail R)) :
    DifferentiableOn ℂ (fun w : ℂ => f (Fin.cons w z)) (ball 0 (R 0)) := by
  have h : Differentiable ℂ (fun w : ℂ => finConsLinear (z, w)) :=
    finConsLinear.differentiable.comp ((differentiable_const z).prodMk differentiable_id)
  exact hf.comp h.differentiableOn (fun _ hw => mem_polydisc_cons hw hz)

private theorem hasSum_polydiscTaylorCoeff_of_mem_smaller {ρ R : Fin n → ℝ}
    (hρ : ∀ i, 0 < ρ i) (hρR : ∀ i, ρ i < R i) {f : (Fin n → ℂ) → ℂ}
    (hf : DifferentiableOn ℂ f (polydisc R)) {z : Fin n → ℂ} (hz : z ∈ polydisc ρ) :
    HasSum (fun k : Fin n → ℕ => polydiscTaylorCoeff ρ f k * ∏ i, z i ^ k i) (f z) := by
  induction n with
  | zero =>
    have hz0 : z = 0 := Subsingleton.elim _ _
    subst z
    simp [polydiscTaylorCoeff]
  | succ n ih =>
    let c (a : ℕ) := firstTaylorCoeff (ρ 0) f a
    let term (k : Fin (n + 1) → ℕ) := polydiscTaylorCoeff ρ f k * ∏ i, z i ^ k i
    let e := Fin.consEquiv (fun _ : Fin (n + 1) => ℕ)
    have ht : Summable term :=
      (summable_norm_polydiscTaylorCoeff_of_mem_smaller hρ hρR hf hz).of_norm
    have hprod := e.hasSum_iff.mpr ht.hasSum
    have hfiber (a : ℕ) : HasSum (fun k : Fin n → ℕ => term (e (a, k)))
        (c a (Fin.tail z) * z 0 ^ a) := by
      have h := ih (fun i => hρ i.succ) (fun i => hρR i.succ)
        (differentiableOn_firstTaylorCoeff (hρ 0) (hρR 0) hf a) (fun i => hz i.succ)
      convert h.mul_right (z 0 ^ a) using 1
      · funext k
        change polydiscTaylorCoeff ρ f (Fin.cons a k) * (∏ i, z i ^ Fin.cons a k i) =
          (polydiscTaylorCoeff (Fin.tail ρ) (c a) k * ∏ i, Fin.tail z i ^ k i) * z 0 ^ a
        simp only [polydiscTaylorCoeff, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ,
          Fin.tail_cons]
        exact (mul_left_comm _ _ _).trans (mul_comm _ _)
      · rfl
    have hsum := hprod.prod_fiberwise hfiber
    have hzR : z ∈ polydisc R := fun i => (hz i).trans (hρR i)
    have htaylor := SeveralComplex.hasSum_taylorCoeff (hρ 0) (hρR 0)
      (f := fun p : (Fin n → ℂ) × ℂ => f (Fin.cons p.2 p.1))
      (z := Fin.tail z)
      (differentiableOn_polydiscSlice hf (fun i => hzR i.succ))
      (show z 0 ∈ ball 0 (R 0) by simpa only [mem_ball, dist_zero_right] using hzR 0)
    have heq : (∑' k, term k) = f z := by
      apply hsum.unique
      simpa only [c, firstTaylorCoeff, sub_zero, Fin.cons_self_tail] using htaylor
    exact heq ▸ ht.hasSum

/-- The iterated Cauchy coefficient depends only on the values on the product of circles. -/
theorem polydiscTaylorCoeff_congr {ρ : Fin n → ℝ} (hρ : ∀ i, 0 ≤ ρ i)
    {f g : (Fin n → ℂ) → ℂ}
    (h : ∀ z, (∀ i, ‖z i‖ = ρ i) → f z = g z) (k : Fin n → ℕ) :
    polydiscTaylorCoeff ρ f k = polydiscTaylorCoeff ρ g k := by
  induction n with
  | zero => exact h 0 (fun i => Fin.elim0 i)
  | succ n ih =>
    simp only [polydiscTaylorCoeff]
    apply ih (fun i => hρ i.succ)
    intro z hz
    unfold firstTaylorCoeff SeveralComplex.taylorCoeff
    congr 1
    refine circleIntegral.integral_congr (hρ 0) fun w hw => ?_
    refine congrArg (fun v : ℂ => (1 / (w - 0) ^ (k 0 + 1)) • v) (h (Fin.cons w z) ?_)
    intro i
    refine Fin.cases ?_ (fun j => ?_) i
    · simpa only [Fin.cons_zero, mem_sphere, dist_zero_right] using hw
    · simpa only [Fin.cons_succ, Fin.tail] using hz j

/-- The Taylor coefficient is independent of the positive radii chosen inside the polydisc. -/
theorem polydiscTaylorCoeff_eq {ρ σ R : Fin n → ℝ} (hρ : ∀ i, 0 < ρ i) (hσ : ∀ i, 0 < σ i)
    (hρR : ∀ i, ρ i < R i) (hσR : ∀ i, σ i < R i) {f : (Fin n → ℂ) → ℂ}
    (hf : DifferentiableOn ℂ f (polydisc R)) (k : Fin n → ℕ) :
    polydiscTaylorCoeff ρ f k = polydiscTaylorCoeff σ f k := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [polydiscTaylorCoeff]
    calc
      _ = polydiscTaylorCoeff (Fin.tail ρ) (firstTaylorCoeff (σ 0) f (k 0)) (Fin.tail k) := by
        apply polydiscTaylorCoeff_congr (fun i => (hρ i.succ).le)
        intro z hz
        have hslice := differentiableOn_polydiscSlice hf
          (show z ∈ polydisc (Fin.tail R) from fun i => (hz i).trans_lt (hρR i.succ))
        have h₁ := SeveralComplex.taylorCoeff_eq (hρ 0) (hρR 0)
          (f := fun p : (Fin n → ℂ) × ℂ => f (Fin.cons p.2 p.1)) hslice (k 0)
        have h₂ := SeveralComplex.taylorCoeff_eq (hσ 0) (hσR 0)
          (f := fun p : (Fin n → ℂ) × ℂ => f (Fin.cons p.2 p.1)) hslice (k 0)
        exact h₁.trans h₂.symm
      _ = _ := ih (fun i => hρ i.succ) (fun i => hσ i.succ) (fun i => hρR i.succ)
        (fun i => hσR i.succ) (differentiableOn_firstTaylorCoeff (hσ 0) (hσR 0) hf (k 0))
        (Fin.tail k)

private theorem exists_intermediate_radii {R : Fin n → ℝ} {z : Fin n → ℂ}
    (hz : z ∈ polydisc R) : ∃ σ : Fin n → ℝ, z ∈ polydisc σ ∧ ∀ i, σ i < R i := by
  refine ⟨fun i => (‖z i‖ + R i) / 2, fun i => ?_, fun i => ?_⟩
  · have hi : ‖z i‖ < R i := hz i
    change ‖z i‖ < (‖z i‖ + R i) / 2
    linarith
  · have hi : ‖z i‖ < R i := hz i
    linarith

/-- A function holomorphic on a polydisc is the sum of its Taylor series at the origin. -/
theorem hasSum_polydiscTaylorCoeff {ρ R : Fin n → ℝ} (hρ : ∀ i, 0 < ρ i)
    (hρR : ∀ i, ρ i < R i) {f : (Fin n → ℂ) → ℂ}
    (hf : DifferentiableOn ℂ f (polydisc R)) {z : Fin n → ℂ} (hz : z ∈ polydisc R) :
    HasSum (fun k : Fin n → ℕ => polydiscTaylorCoeff ρ f k * ∏ i, z i ^ k i) (f z) := by
  obtain ⟨σ, hzσ, hσR⟩ := exists_intermediate_radii hz
  have hσ : ∀ i, 0 < σ i := fun i => (norm_nonneg _).trans_lt (hzσ i)
  simpa only [polydiscTaylorCoeff_eq hρ hσ hρR hσR hf] using
    hasSum_polydiscTaylorCoeff_of_mem_smaller hσ hσR hf hzσ

/-- The Taylor series is absolutely summable at each point of the polydisc. -/
theorem summable_norm_polydiscTaylorCoeff {ρ R : Fin n → ℝ} (hρ : ∀ i, 0 < ρ i)
    (hρR : ∀ i, ρ i < R i) {f : (Fin n → ℂ) → ℂ}
    (hf : DifferentiableOn ℂ f (polydisc R)) {z : Fin n → ℂ} (hz : z ∈ polydisc R) :
    Summable fun k : Fin n → ℕ => ‖polydiscTaylorCoeff ρ f k * ∏ i, z i ^ k i‖ := by
  obtain ⟨σ, hzσ, hσR⟩ := exists_intermediate_radii hz
  have hσ : ∀ i, 0 < σ i := fun i => (norm_nonneg _).trans_lt (hzσ i)
  simpa only [polydiscTaylorCoeff_eq hρ hσ hρR hσR hf] using
    summable_norm_polydiscTaylorCoeff_of_mem_smaller hσ hσR hf hzσ

end Langlands.Analysis
