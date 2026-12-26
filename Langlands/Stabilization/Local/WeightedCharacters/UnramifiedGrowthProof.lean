import Langlands.Stabilization.Local.WeightedCharacters.UnramifiedGrowth
import Langlands.Stabilization.Local.WeightedCharacters.RankOneProof
import Langlands.LinearAlgebra.GMFamilySplittingMeasures

/-! # Growth and analytic continuation through the imaginary axis -/

noncomputable section
set_option autoImplicit false
namespace Langlands.Stabilization.Local.WeightedCharacters

open Langlands.Stabilization.Local.Weighted
open Langlands.TraceFormula.TwistedDiscrete.GlobalWeightedCharacter
open MeasureTheory

universe u v w x y

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

private theorem spanning_of_nonzero {A P Q : Submodule ℝ E} (hp : A ≤ P) (hq : A ≤ Q)
    (h : (descentD A ⊤ P Q : ℂ) ≠ 0) : P ⊔ Q = ⊤ := by
  have hn : descentD A ⊤ P Q ≠ 0 := fun he => h (by rw [he, Complex.ofReal_zero])
  simp only [descentD, GMFamily.dDescent, top_inf_eq] at hn
  have hd := ((GMFamily.measureFactor_ne_zero_iff (Submodule.orthogonal_le hp)
    (Submodule.orthogonal_le hq)).mp hn).1
  exact Submodule.orthogonal_eq_bot_iff.mp (by rw [← Submodule.inf_orthogonal, hd.eq_bot])

variable [MeasurableSpace E] [BorelSpace E] (μ : Measure E) [μ.IsAddHaarMeasure]
    {V : Type y} [NormedAddCommGroup V] [NormedSpace ℂ V] {axis : E →ₗ[ℝ] V}
    {ι : Type w} {N : ι → ℕ} {A : Submodule ℝ E}

private def Growth (axis : E →ₗ[ℝ] V) (A : Submodule ℝ E) (r : V → ℂ) : Prop :=
  (∀ x : E, AnalyticAt ℂ r (axis x)) ∧
  (∀ (x : E) (v : A), r (axis (x + v)) = r (axis x)) ∧
  ∃ n, WeightedL1 μ (r ∘ axis) n

private theorem block_growth (hN : ∀ i, 1 < N i) (b : WeightBlock N axis A)
    (hb : b.ScalarBounds) : Growth μ axis A b.value := by
  cases b with
  | base => exact ⟨fun _ => analyticAt_const, fun _ _ => rfl, _, weightedL1_one μ⟩
  | absent =>
    refine ⟨fun _ => analyticAt_const, fun _ _ => rfl, 0, ?_⟩
    simp [WeightBlock.value, WeightedL1]
  | line D p q hq hk hp =>
    have hr := rankOne_regular hN D
    refine ⟨?_, ?_, ?_⟩
    · intro x
      exact (hr.2.2.1 (p (axis x)) (by simp [hp])).comp (p.analyticAt _)
    · intro x v
      have hv : q (v : E) = 0 := LinearMap.mem_ker.mp (hk.symm ▸ v.property)
      simp only [WeightBlock.value, hp, map_add q, hv, add_zero]
    · unfold WeightBlock.ScalarBounds at hb
      choose n hn using hb
      obtain h := (hr.2.2.2 n hn volume).comp_surjective μ q hq
      exact ⟨_, by simpa only [WeightBlock.value, Function.comp_def, hp] using h⟩

variable {Z : Type} [CommGroup Z] {T : Subgroup Z} {Λ : Type v} (S : UnramifiedSystem T E Λ)

private theorem step_growth (hM : S.aM = ⊤) (l : Λ)
    (hsub : ∀ b : ↥(S.pairs l), S.a l ≤ S.a b.val.1 ∧ S.a l ≤ S.a b.val.2)
    (f g : Λ → V → ℂ) (hf : ∀ j, Growth μ axis (S.a j) (f j))
    (hg : ∀ j, Growth μ axis (S.a j) (g j)) :
    Growth μ axis (S.a l) (fun z => S.ordinaryStep (fun j => f j z) (fun j => g j z) l) := by
  refine ⟨?_, ?_, ?_⟩
  · intro x
    unfold UnramifiedSystem.ordinaryStep
    refine Finset.analyticAt_fun_sum _ fun b _ => ?_
    exact (analyticAt_const.mul ((hf b.val.1).1 x)).mul ((hg b.val.2).1 x)
  · intro x v
    refine Finset.sum_congr rfl fun b _ => ?_
    exact congrArg₂ (· * ·) (congrArg (_ * ·) ((hf b.val.1).2.1 x ⟨v, (hsub b).1 v.property⟩))
      ((hg b.val.2).2.1 x ⟨v, (hsub b).2 v.property⟩)
  · let d := fun b : ↥(S.pairs l) =>
      (descentD (S.a l) S.aM (S.a b.val.1) (S.a b.val.2) : ℂ)
    have h := weightedL1_descent (μ := μ) d (fun b => f b.val.1 ∘ axis)
      (fun b => g b.val.2 ∘ axis) (fun b _ => ⟨(hf _).2.2, (hg _).2.2⟩)
      (fun b hb => ⟨S.a b.val.2, S.a b.val.1, sup_comm _ _ |>.trans
        (spanning_of_nonzero (hsub b).1 (hsub b).2 (by rw [← hM]; exact hb)),
        (hf _).2.1, (hg _).2.1⟩)
    unfold descent at h
    simpa only [UnramifiedSystem.ordinaryStep, Function.comp_def, d, mul_assoc] using h

theorem unramifiedGrowth : UnramifiedGrowthStatement.{u,v,w,x,y} := by
  intro Z _ T E _ _ _ _ _ μ _ Λ S hM hsub ι N hN I V _ _ axis B hB a l
  have ht (t : WeightTree I) (j : Λ) : Growth μ axis (S.a j) (S.character B t j) := by
    induction t generalizing j with
    | single i => exact block_growth μ hN (B i j) (hB i j)
    | join a b ha hb =>
      exact step_growth μ S hM j (hsub j) (S.character B a) (S.character B b) ha hb
  obtain ⟨ha, hi, n, hn⟩ := ht a l
  exact ⟨ha, hi, ⟨n, hn⟩, hn.pairing, fun f => rfl⟩

end Langlands.Stabilization.Local.WeightedCharacters
