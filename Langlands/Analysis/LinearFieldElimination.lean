import Langlands.Analysis.LinearFieldGerms
import Mathlib.LinearAlgebra.Eigenspace.Minpoly
import Mathlib.LinearAlgebra.Dual.Lemmas

/-! # Elimination among positively graded fields -/

noncomputable section

namespace Langlands.Analysis.LinearField

open Set Filter TopologicalSpace Distribution Module
open scoped ContDiff Distributions Topology

universe u v

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] {Ω : Opens E}
  {ι : Type v} {L : ι → End ℝ E} {z : ι → ℂ} {p q : E → ℝ}

theorem Bounded.const (c : ℝ) : Bounded L (fun _ => c) := by
  apply Bounded.step contDiff_const
  intro i
  rw [show D (L i) (fun _ => c) = 0 by ext; simp [D]]
  exact .zero

theorem Bounded.add (hp : Bounded L p) (hq : Bounded L q) : Bounded L (p + q) := by
  induction hp generalizing q with
  | zero => rwa [zero_add]
  | @step p hp hd ih =>
    apply Bounded.step (p := p + q) (hp.add hq.smooth)
    intro i
    cases hq with
    | zero => rw [add_zero]; exact hd i
    | @step q hq hd' =>
      rw [show D (L i) (p + q) = D (L i) p + D (L i) q by
        ext y; simp [D, fderiv_add (hp.differentiable (by simp) y) (hq.differentiable (by simp) y)]]
      exact ih i (hd' i)

theorem Bounded.mul (hp : Bounded L p) (hq : Bounded L q) : Bounded L (p * q) := by
  induction hp generalizing q with
  | zero => rw [zero_mul]; exact .zero
  | @step p hp hd ih =>
    induction hq with
    | zero => rw [mul_zero]; exact .zero
    | @step q hq hd' ih' =>
      apply Bounded.step (p := p * q) (hp.mul hq)
      intro i
      rw [show D (L i) (p * q) = D (L i) p * q + p * D (L i) q by
        ext y
        simp [D, fderiv_mul (hp.differentiable (by simp) y) (hq.differentiable (by simp) y),
          mul_comm, add_comm]]
      exact (ih i (.step hq hd')).add (ih' i)

theorem Bounded.sub (hp : Bounded L p) (hq : Bounded L q) : Bounded L (p - q) := by
  rw [sub_eq_add_neg, ← neg_one_mul]
  exact hp.add ((Bounded.const (-1)).mul hq)

variable [FiniteDimensional ℝ E]

/-- A linear form has bounded derivative length since the weights of the
endomorphisms involved grow by at least one at each step. -/
theorem bounded_linear (h : ∃ H : End ℝ E, ∀ i, ∃ w : ℝ, 1 ≤ w ∧ H * L i - L i * H = w • L i)
    (l : E →ₗ[ℝ] ℝ) : Bounded L l := by
  obtain ⟨H, hH⟩ := h
  let ad : End ℝ (End ℝ E) :=
    { toFun := fun A => H * A - A * H
      map_add' := by intros; simp [mul_add, add_mul]; abel
      map_smul' := by intros; simp [smul_sub] }
  obtain ⟨b, hb⟩ := (End.finite_hasEigenvalue ad).bddAbove
  have main (n : ℕ) (A : End ℝ E) (w : ℝ) (hw : H * A - A * H = w • A)
      (hn : b < w + n) : Bounded L (fun y => l (A y)) := by
    induction n generalizing A w with
    | zero =>
      have e : A = 0 := by
        by_contra ha
        have le : w ≤ b := hb (End.hasEigenvalue_of_hasEigenvector
          ⟨End.mem_eigenspace_iff.mpr hw, ha⟩)
        simp [not_lt.mpr le] at hn
      rw [e, show (fun y => l ((0 : End ℝ E) y)) = 0 by ext; simp]
      exact .zero
    | succ n ih =>
      let f := LinearMap.toContinuousLinearMap (l.comp A)
      apply Bounded.step (p := fun y => l (A y)) f.contDiff
      intro i
      obtain ⟨v, hv, he⟩ := hH i
      have hd : D (L i) (fun y => l (A y)) = fun y => l ((A * L i) y) := by
        ext y
        change fderiv ℝ f y _ = f (L i y)
        rw [f.hasFDerivAt.fderiv]
      rw [hd]
      refine ih (A * L i) (w + v) ?_ (by push_cast at hn; linarith)
      rw [add_smul, ← smul_mul_assoc, ← mul_smul_comm v A, ← hw, ← he]
      noncomm_ring
  obtain ⟨m, hm⟩ := exists_nat_gt b
  exact main m 1 0 (by simp) (by simpa using hm)

/-- A smooth field with an equation inherited by all the joint eigengerms.
Only the imaginary part `v` of the multiplier is specified. -/
structure Relation (Ω : Opens E) (L : ι → End ℝ E) (z : ι → ℂ) (F : E → E) (v : E → ℝ) : Prop where
  smooth : ContDiff ℝ ∞ F
  coords : ∀ l : E →ₗ[ℝ] ℝ, Bounded L (fun y => l (F y))
  law : ∃ (b : E → ℂ) (hb : ContDiff ℝ ∞ b), (∀ y, (b y).im = v y) ∧
    ∀ (x : E) (T : 𝓓(Ω, ℂ) →L[ℂ] ℂ), Eigen L z x T →
      ∀ᶠ U in (𝓝 x).smallSets, ∀ a : 𝓓(Ω, ℂ), tsupport a ⊆ U →
        ∃ t : 𝓓(Ω, ℂ), (∀ y, t y = fderiv ℝ a y (F y)) ∧ T t = T (multiplyTest b hb a)

variable {F G : E → E} {v w : E → ℝ}

theorem Relation.linear (h : ∃ H : End ℝ E, ∀ i, ∃ r : ℝ, 1 ≤ r ∧ H * L i - L i * H = r • L i)
    (i : ι) : Relation Ω L z (L i) (fun _ => (z i).im) := by
  refine ⟨(LinearMap.toContinuousLinearMap (L i)).contDiff,
    fun l => bounded_linear h (l.comp (L i)), fun _ => z i, contDiff_const, fun _ => rfl, ?_⟩
  intro x T hT
  filter_upwards [hT i] with U hu a ha
  refine ⟨diffTest (L i) a, fun _ => rfl, ?_⟩
  rw [hu a ha, show multiplyTest (fun _ => z i) contDiff_const a = z i • a by
      apply TestFunction.ext; intro y; rfl, map_smul, smul_eq_mul]

theorem Relation.sub (h : Relation Ω L z F v) (k : Relation Ω L z G w) :
    Relation Ω L z (F - G) (v - w) := by
  obtain ⟨b, hb, eb, hB⟩ := h.law
  obtain ⟨c, hc, ec, hC⟩ := k.law
  refine ⟨h.smooth.sub k.smooth, ?_, b - c, hb.sub hc, ?_, ?_⟩
  · intro l
    simp only [Pi.sub_apply, map_sub]
    exact (h.coords l).sub (k.coords l)
  · simp [eb, ec]
  intro x T hT
  filter_upwards [hB x T hT, hC x T hT] with U hu hv a ha
  obtain ⟨t, ht, et⟩ := hu a ha
  obtain ⟨s, hs, es⟩ := hv a ha
  refine ⟨t - s, fun y => ?_, ?_⟩
  · change t y - s y = _
    simp [ht, hs]
  rw [map_sub, et, es, ← map_sub]
  apply congrArg T; apply TestFunction.ext; intro y
  exact (sub_mul (b y) (c y) (a y)).symm

theorem Relation.smul (h : Relation Ω L z F v) (hp : Bounded L p) :
    Relation Ω L z (p • F) (p * v) := by
  obtain ⟨b, hb, eb, hB⟩ := h.law
  let d : E → ℝ := fun y => fderiv ℝ p y (F y)
  have hd : ContDiff ℝ ∞ d := (hp.smooth.fderiv_right (by simp)).clm_apply h.smooth
  let c := (Complex.ofRealCLM ∘ p) * b - Complex.ofRealCLM ∘ d
  have hc : ContDiff ℝ ∞ c :=
    ((Complex.ofRealCLM.contDiff.comp hp.smooth).mul hb).sub (Complex.ofRealCLM.contDiff.comp hd)
  refine ⟨hp.smooth.smul h.smooth, ?_, c, hc, ?_, ?_⟩
  · intro l
    simp only [Pi.smul_apply', map_smul, smul_eq_mul]
    exact hp.mul (h.coords l)
  · intro y; simp [c, eb]
  intro x T hT
  filter_upwards [hB x T hT] with U hu a ha
  obtain ⟨t, ht, et⟩ := hu (act p hp.smooth a) ((act_sub _ _ _).trans ha)
  refine ⟨t - act d hd a, fun y => ?_, ?_⟩
  · change t y - (d y : ℂ) * a y = _
    rw [ht, Pi.smul_apply', map_smul]
    have he := (Complex.ofRealCLM.hasFDerivAt.comp y
      (hp.smooth.differentiable (by simp) y).hasFDerivAt).mul
      (a.contDiff.differentiable (by simp) y).hasFDerivAt
    change fderiv ℝ ((Complex.ofRealCLM ∘ p) * ⇑a) y (F y) - _ = _
    rw [he.fderiv]
    simp [d, Complex.real_smul, mul_comm]
  rw [map_sub, et, ← map_sub]
  apply congrArg T; apply TestFunction.ext; intro y
  change b y * ((p y : ℂ) * a y) - d y * a y = ((p y : ℂ) * b y - d y) * a y
  ring

variable [Fintype ι]

/-- Eliminate one field at a time. The multiplier `q` records the region of
the support on which all the pivots chosen so far are nonzero. -/
theorem eliminate (Z : Set E) (s : Finset ι) (F : ι → E → E) (v : ι → E → ℝ)
    (h : ∀ i, Relation Ω L z (F i) (v i)) (off : ∀ i ∉ s, F i = 0 ∧ v i = 0)
    (hq : Bounded L q) (hne : ∃ x ∈ Z, q x ≠ 0)
    (hk : ∀ x ∈ Z, q x ≠ 0 → ∃ c : ι → ℝ, ∑ i, c i • F i x = 0 ∧ ∑ i, c i * v i x ≠ 0) :
    ∃ (G : E → E) (w : E → ℝ), Relation Ω L z G w ∧
      (∀ x ∈ Z, G x = 0) ∧ ∃ x ∈ Z, w x ≠ 0 := by
  classical
  induction s using Finset.strongInductionOn generalizing F v q
  · rename_i s ih
    by_cases hp : ∃ y ∈ Z, q y ≠ 0 ∧ ∃ i, F i y ≠ 0
    · obtain ⟨y, hy, hq', i, hi⟩ := hp
      have his : i ∈ s := by
        by_contra hni
        exact hi (by rw [(off i hni).1]; rfl)
      obtain ⟨l, hl⟩ := Module.Projective.exists_dual_ne_zero ℝ hi
      let a (j : ι) (x : E) := l (F j x)
      have ha (j : ι) : Bounded L (a j) := (h j).coords l
      let G (j : ι) := a i • F j - a j • F i
      let w (j : ι) := a i * v j - a j * v i
      refine ih (s.erase i) (Finset.erase_ssubset his) G w
        (fun j => ((h j).smul (ha i)).sub ((h i).smul (ha j))) ?_
        (hq.mul (ha i)) ⟨y, hy, mul_ne_zero hq' hl⟩ ?_
      · intro j hj
        by_cases hji : j = i
        · subst j; simp [G, w]
        have hjs : j ∉ s := fun hjs => hj (Finset.mem_erase.mpr ⟨hji, hjs⟩)
        have e : a j = 0 := by ext; simp [a, (off j hjs).1]
        simp [G, w, e, (off j hjs).1, (off j hjs).2]
      intro x hx hxq
      obtain ⟨h1, h2⟩ := mul_ne_zero_iff.mp (show q x * a i x ≠ 0 from hxq)
      obtain ⟨c, hc, hc'⟩ := hk x hx h1
      have hz : ∑ j, c j * a j x = 0 := by
        simpa [a] using congrArg l hc
      refine ⟨c, ?_, ?_⟩
      · calc
          ∑ j, c j • G j x = a i x • (∑ j, c j • F j x) -
              (∑ j, c j * a j x) • F i x := by
            rw [Finset.smul_sum, Finset.sum_smul, ← Finset.sum_sub_distrib]
            apply Finset.sum_congr rfl; intro j _
            simp [G, Pi.smul_apply', smul_sub, smul_smul, mul_comm]
          _ = 0 := by rw [hc, hz, smul_zero, zero_smul, sub_zero]
      · have he : ∑ j, c j * w j x = a i x * (∑ j, c j * v j x) -
            (∑ j, c j * a j x) * v i x := by
          rw [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_sub_distrib]
          apply Finset.sum_congr rfl; intro j _
          simp only [w, Pi.sub_apply, Pi.mul_apply]; ring
        rw [he, hz, zero_mul, sub_zero]; exact mul_ne_zero h2 hc'
    obtain ⟨x, hx, hxq⟩ := hne
    obtain ⟨c, _, hc⟩ := hk x hx hxq
    have hvi : ∃ i, v i x ≠ 0 := by
      by_contra! he
      exact hc (by simp [he])
    obtain ⟨i, hi⟩ := hvi
    refine ⟨q • F i, q * v i, (h i).smul hq, ?_, x, hx, mul_ne_zero hxq hi⟩
    intro y hy
    change q y • F i y = 0
    by_cases hq' : q y = 0
    · rw [hq', zero_smul]
    rw [show F i y = 0 from Classical.byContradiction fun he => hp ⟨y, hy, hq', i, he⟩, smul_zero]

end Langlands.Analysis.LinearField
