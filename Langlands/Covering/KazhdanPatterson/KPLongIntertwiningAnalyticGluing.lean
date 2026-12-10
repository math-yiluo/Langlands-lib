import Langlands.Covering.KazhdanPatterson.KPPlaceSetLongSphericalFactorization
import Langlands.Covering.KazhdanPatterson.KPEisensteinChamberGluing
import Langlands.Analysis.SeveralComplex.DifferentiableAnalytic

/-! # Analytic uniqueness for the completed long intertwining comparison -/

noncomputable section

set_option autoImplicit false

namespace Langlands.KazhdanPatterson

open Filter Set
open scoped _root_.Topology

variable {r : ℕ}

/-- The convergence chamber truncated by a common lower bound on the real parts of
the arguments of the completed root factors. -/
def kpLongIntertwiningComparisonSet (l : Fin r → ℝ) (n : ℕ) (B : ℝ) :
    Set (Fin r → ℂ) :=
  kpEisensteinConvergenceSet l ∩ {ν | ∀ i j, i < j → B < ((n : ℂ) * (ν i - ν j)).re}

/-- The common right-hand region for the long intertwining comparison is open. -/
theorem isOpen_kpLongIntertwiningComparisonSet (l : Fin r → ℝ) (n : ℕ) (B : ℝ) :
    IsOpen (kpLongIntertwiningComparisonSet l n B) := by
  have heq : {ν : Fin r → ℂ | ∀ i j, i < j → B < ((n : ℂ) * (ν i - ν j)).re} =
      ⋂ i : Fin r, ⋂ j : Fin r, ⋂ (_ : i < j),
        {ν : Fin r → ℂ | B < ((n : ℂ) * (ν i - ν j)).re} := by
    ext ν
    simp
  unfold kpLongIntertwiningComparisonSet
  rw [heq]
  exact (isOpen_kpEisensteinConvergenceSet l).inter
    (isOpen_iInter_of_finite fun i => isOpen_iInter_of_finite fun j =>
      isOpen_iInter_of_finite fun _ => isOpen_lt continuous_const (by fun_prop))

/-- A real deformation decreasing sufficiently rapidly in the index belongs to the comparison
region, for any common lower bound. -/
theorem nonempty_kpLongIntertwiningComparisonSet {l : Fin r → ℝ} (hl : StrictAnti l)
    (n : ℕ) [NeZero n] (B : ℝ) : (kpLongIntertwiningComparisonSet l n B).Nonempty := by
  let C := max B 0 + 2
  have hC : 1 < C := by dsimp [C]; linarith [le_max_right B (0 : ℝ)]
  have hBC : B < C := by dsimp [C]; linarith [le_max_left B (0 : ℝ)]
  have hn : (1 : ℝ) ≤ n := by exact_mod_cast NeZero.pos n
  let ν (i : Fin r) : ℂ := ((-C * (i.val : ℝ)) : ℝ)
  have hgap (i j : Fin r) (hij : i < j) : 1 ≤ (j.val : ℝ) - i.val := by
    have h : i.val + 1 ≤ j.val := Fin.lt_def.mp hij
    have hc : (i.val : ℝ) + 1 ≤ j.val := by exact_mod_cast h
    linarith
  have hdiff (i j : Fin r) (hij : i < j) : C ≤ (ν i).re - (ν j).re := by
    simp only [ν, Complex.ofReal_re]
    nlinarith [mul_nonneg (show 0 ≤ C by linarith) (sub_nonneg.mpr (hgap i j hij))]
  refine ⟨ν, ?_, ?_⟩
  · intro i j hij
    have hij' : i < j := Fin.lt_def.mpr (by omega)
    have := hl hij'
    have := hdiff i j hij'
    linarith
  · intro i j hij
    simp only [Complex.mul_re, Complex.natCast_re, Complex.natCast_im, zero_mul,
      sub_zero, Complex.sub_re]
    calc
      B < C := hBC
      _ = 1 * C := (one_mul _).symm
      _ ≤ (n : ℝ) * ((ν i).re - (ν j).re) :=
        mul_le_mul hn (hdiff i j hij) (by linarith) (Nat.cast_nonneg n)

/-- The convergence chamber is contained in the chamber of positive real root gaps. -/
theorem kpEisensteinConvergenceSet_subset_kpExceptionalIntertwiningChamber (l : Fin r → ℝ) :
    kpEisensteinConvergenceSet l ⊆ kpExceptionalIntertwiningChamber l := by
  cases r with
  | zero =>
    intro ν _ i
    exact Fin.elim0 i
  | succ r =>
    intro ν hν
    refine Fin.strictAnti_iff_succ_lt.mpr fun i => ?_
    have := hν i.castSucc i.succ rfl
    linarith

/-- The positive chamber is open. -/
theorem isOpen_kpExceptionalIntertwiningChamber (l : Fin r → ℝ) :
    IsOpen (kpExceptionalIntertwiningChamber l) := by
  have heq : kpExceptionalIntertwiningChamber l =
      ⋂ i : Fin r, ⋂ j : Fin r, ⋂ (_ : i < j),
        {ν : Fin r → ℂ | l j + (ν j).re < l i + (ν i).re} := by
    ext ν
    simp only [kpExceptionalIntertwiningChamber, mem_ofPred_eq, mem_iInter, StrictAnti]
  rw [heq]
  exact isOpen_iInter_of_finite fun i => isOpen_iInter_of_finite fun j =>
    isOpen_iInter_of_finite fun _ => isOpen_lt (by fun_prop) (by fun_prop)

/-- The positive chamber is convex. -/
theorem convex_kpExceptionalIntertwiningChamber (l : Fin r → ℝ) :
    Convex ℝ (kpExceptionalIntertwiningChamber l) := by
  intro x hx y hy a b ha hb hab i j hij
  have hxij := sub_pos.mpr (hx hij)
  have hyij := sub_pos.mpr (hy hij)
  simp only [Pi.add_apply, Pi.smul_apply, Complex.add_re, Complex.smul_re, smul_eq_mul]
  obtain ha' | rfl := ha.lt_or_eq
  · have hpos := add_pos_of_pos_of_nonneg (mul_pos ha' hxij) (mul_nonneg hb hyij.le)
    have heq : l i + (a * (x i).re + b * (y i).re) - (l j + (a * (x j).re + b * (y j).re)) =
        a * ((l i + (x i).re) - (l j + (x j).re)) +
          b * ((l i + (y i).re) - (l j + (y j).re)) := by
      linear_combination (l j - l i) * hab
    change 0 < a * ((l i + (x i).re) - (l j + (x j).re)) +
      b * ((l i + (y i).re) - (l j + (y j).re)) at hpos
    linarith
  · have hb' : b = 1 := by linarith
    simpa [hb'] using hy hij

/-- Holomorphic functions on the positive chamber agree there if they agree throughout
the common right-hand region. -/
theorem eqOn_kpExceptionalIntertwiningChamber_of_comparison {l : Fin r → ℝ} (hl : StrictAnti l)
    (n : ℕ) [NeZero n] (B : ℝ) {f g : (Fin r → ℂ) → ℂ}
    (hf : DifferentiableOn ℂ f (kpExceptionalIntertwiningChamber l))
    (hg : DifferentiableOn ℂ g (kpExceptionalIntertwiningChamber l))
    (heq : EqOn f g (kpLongIntertwiningComparisonSet l n B)) :
    EqOn f g (kpExceptionalIntertwiningChamber l) := by
  have ho := isOpen_kpExceptionalIntertwiningChamber l
  obtain ⟨ν, hν⟩ := nonempty_kpLongIntertwiningComparisonSet hl n B
  have hfa := Langlands.Analysis.SeveralComplex.analyticOnNhd_of_differentiableOn ho hf
  have hga := Langlands.Analysis.SeveralComplex.analyticOnNhd_of_differentiableOn ho hg
  have hfg : f =ᶠ[𝓝 ν] g := by
    filter_upwards [(isOpen_kpLongIntertwiningComparisonSet l n B).mem_nhds hν] with s hs
    exact heq hs
  exact hfa.eqOn_of_preconnected_of_eventuallyEq hga
    (convex_kpExceptionalIntertwiningChamber l).isPreconnected
    (kpEisensteinConvergenceSet_subset_kpExceptionalIntertwiningChamber l hν.1) hfg

open scoped Classical in
local notation "roots₊" r => (Finset.univ.filter (fun ij : Fin r × Fin r => Prod.fst ij < Prod.snd ij))

set_option maxHeartbeats 550000 in
open scoped Classical in
/-- The completed comparison on the far right extends to every regular point in the convergence
chamber. Restricting to the complex affine line through a comparison point and the point of
interest permits the one-variable meromorphic identity theorem. -/
theorem kpLongIntertwining_completed_comparison_of_comparison
    {l : Fin r → ℝ} (hl : StrictAnti l) (n : ℕ) [NeZero n] (B : ℝ)
    (Λ : Fin r → Fin r → ℂ → ℂ) (hΛ : ∀ i j, i < j → MeromorphicOn (Λ i j) univ)
    {M E : (Fin r → ℂ) → ℂ}
    (hM : DifferentiableOn ℂ M (kpEisensteinConvergenceSet l))
    (hE : DifferentiableOn ℂ E (kpExceptionalIntertwiningChamber l))
    (heq : ∀ ν ∈ kpLongIntertwiningComparisonSet l n B,
      (∏ ij ∈ roots₊ r, Λ ij.1 ij.2 (1 + n * (ν ij.1 - ν ij.2))) * M ν =
        (∏ ij ∈ roots₊ r, Λ ij.1 ij.2 (n * (ν ij.1 - ν ij.2))) * E ν)
    {ν : Fin r → ℂ} (hν : ν ∈ kpEisensteinConvergenceSet l)
    (hreg : ∀ ij ∈ roots₊ r, AnalyticAt ℂ (Λ ij.1 ij.2) (n * (ν ij.1 - ν ij.2)) ∧
      AnalyticAt ℂ (Λ ij.1 ij.2) (1 + n * (ν ij.1 - ν ij.2))) :
    (∏ ij ∈ roots₊ r, Λ ij.1 ij.2 (1 + n * (ν ij.1 - ν ij.2))) * M ν =
      (∏ ij ∈ roots₊ r, Λ ij.1 ij.2 (n * (ν ij.1 - ν ij.2))) * E ν := by
  obtain ⟨ν₀, hν₀⟩ := nonempty_kpLongIntertwiningComparisonSet hl n B
  let line (s : ℂ) := s • (ν - ν₀) + ν₀
  have hline₀ : line 0 = ν₀ := by simp [line]
  have hline₁ : line 1 = ν := by simp [line]
  have hline : Differentiable ℂ line := by dsimp only [line]; fun_prop
  let U := line ⁻¹' kpEisensteinConvergenceSet l
  have hUo : IsOpen U := (isOpen_kpEisensteinConvergenceSet l).preimage hline.continuous
  have hUc : Convex ℝ U := by
    intro x hx y hy a b ha hb hab
    change line (a • x + b • y) ∈ kpEisensteinConvergenceSet l
    have hxy : line (a • x + b • y) = a • line x + b • line y := by
      dsimp only [line]
      have hsum : a • ν₀ + b • ν₀ = ν₀ := by rw [← add_smul, hab, one_smul]
      rw [add_smul, smul_add, smul_add, ← smul_assoc, ← smul_assoc, add_add_add_comm, hsum]
    rw [hxy]
    exact convex_kpEisensteinConvergenceSet l hx hy ha hb hab
  have hU₀ : (0 : ℂ) ∈ U := by simpa [U, hline₀] using hν₀.1
  have hU₁ : (1 : ℂ) ∈ U := by simpa [U, hline₁] using hν
  let arg (a : ℂ) (ij : Fin r × Fin r) (s : ℂ) :=
    a + n * (line s ij.1 - line s ij.2)
  have harg (a : ℂ) (ij : Fin r × Fin r) : Differentiable ℂ (arg a ij) := by
    dsimp only [arg]
    fun_prop
  let L (a : ℂ) (s : ℂ) := ∏ ij ∈ roots₊ r, Λ ij.1 ij.2 (arg a ij s)
  have hL (a : ℂ) : MeromorphicOn (L a) U :=
    MeromorphicOn.fun_prod fun ij hij s _ =>
      (hΛ _ _ (Finset.mem_filter.mp hij).2 _ (mem_univ _)).comp_analyticAt
        ((harg a ij).analyticAt s)
  have hMan : AnalyticOnNhd ℂ (M ∘ line) U :=
    (hM.comp hline.differentiableOn fun _ hs => hs).analyticOnNhd hUo
  have hEan : AnalyticOnNhd ℂ (E ∘ line) U :=
    (hE.comp hline.differentiableOn fun _ hs =>
      kpEisensteinConvergenceSet_subset_kpExceptionalIntertwiningChamber l hs).analyticOnNhd hUo
  let F (s : ℂ) := L 1 s * M (line s) - L 0 s * E (line s)
  have hF : MeromorphicOn F U := fun s hs =>
    ((hL 1 s hs).mul (hMan s hs).meromorphicAt).sub ((hL 0 s hs).mul (hEan s hs).meromorphicAt)
  have hevent : ∀ᶠ s in 𝓝 (0 : ℂ), line s ∈ kpLongIntertwiningComparisonSet l n B :=
    (hline.continuous.continuousAt.tendsto).eventually
      ((isOpen_kpLongIntertwiningComparisonSet l n B).mem_nhds (hline₀ ▸ hν₀))
  have htop : meromorphicOrderAt F 0 = ⊤ := by
    rw [meromorphicOrderAt_eq_top_iff]
    filter_upwards [nhdsWithin_le_nhds hevent] with s hs
    have := heq (line s) hs
    simpa [F, L, arg, sub_eq_zero] using this
  have htop₁ := hF.meromorphicOrderAt_eq_top_of_isPreconnected hUc.isPreconnected hU₀ hU₁ htop
  have hLan (a : ℂ) (ha : ∀ ij ∈ roots₊ r, AnalyticAt ℂ (Λ ij.1 ij.2) (arg a ij 1)) :
      AnalyticAt ℂ (L a) 1 :=
    (roots₊ r).analyticAt_fun_prod fun ij hij => (ha ij hij).comp ((harg a ij).analyticAt 1)
  have hF₁ : AnalyticAt ℂ F 1 := by
    have h₀ := hLan 0 fun ij hij => by simpa [arg, hline₁] using (hreg ij hij).1
    have h₁ := hLan 1 fun ij hij => by simpa [arg, hline₁] using (hreg ij hij).2
    exact (h₁.mul (hMan 1 hU₁)).sub (h₀.mul (hEan 1 hU₁))
  have h₁ : F 1 = 0 := tendsto_nhds_unique hF₁.continuousAt.continuousWithinAt.tendsto
    (tendsto_const_nhds.congr' ((meromorphicOrderAt_eq_top_iff.mp htop₁).mono fun _ hs => hs.symm))
  simpa [F, L, arg, hline₁, sub_eq_zero] using h₁

end Langlands.KazhdanPatterson
