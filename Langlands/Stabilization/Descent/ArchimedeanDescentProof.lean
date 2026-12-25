import Langlands.Stabilization.Descent.ArchimedeanDescent

/-! # Vanishing by finite splitting, regular orbital tests and a limit -/

noncomputable section

namespace Langlands.Stabilization.Descent

open Coefficient Filter Topology Classical

universe u v w

namespace ArchimedeanExpansion

variable {F : Type} [Field F] [NumberField F] {W : Type u} [Group W] [TopologicalSpace W]
  {s : LeviSeries F W} {V : Type v} [Fintype V] (a : ArchimedeanExpansion s V)

private theorem localLimit (x : s.Fixed) (l : a.L x) (v : V) :
    Tendsto (fun n : ℕ => ∑ r, a.phase x v (1 / (n : ℝ)) * a.term x l v n r)
      atTop (𝓝 (a.orbital x l v)) := by
  have hp := (a.continuous x v).tendsto.comp tendsto_one_div_atTop_nhds_zero_nat
  simpa only [Function.comp_def, a.at_zero, one_mul, Finset.mul_sum] using
    hp.mul (a.approximation x l v)

variable [Fintype s.Fixed]

private theorem limit [DecidableEq V] : Tendsto a.approximant atTop (𝓝 a.value) := by
  have expand (n : ℕ) (x : s.Fixed) :
      ∑ r : a.Family, ∑ l, (a.splitting x l).factor * a.translated r n x l =
      ∑ l, (a.splitting x l).factor *
        ∏ v, ∑ r, a.phase x v (1 / (n : ℝ)) * a.term x l v n r := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [← Finset.mul_sum, Fintype.prod_sum]
    rfl
  unfold approximant value
  simp_rw [expand]
  refine tendsto_finsetSum _ fun x _ => tendsto_const_nhds.mul ?_
  refine tendsto_finsetSum _ fun l _ => tendsto_const_nhds.mul ?_
  exact tendsto_finsetProd _ fun v _ => a.localLimit x l v

private theorem auxiliary_zero (r : a.Family) (t : torusFixed s.θ ⧸ a.common r) (n : ℕ)
    (h : RegularReduction.{u,v,w} a r t n) :
    a.auxiliary r t (a.translated r n) = 0 := by
  obtain ⟨T, _, _, δ, regular, φ, realize, locality, vanishing⟩ := h
  let test : T := ∑ x : s.Fixed with a.label r x = t,
    (iLevi (s.D (s.project x)) s.E : ℂ) • ∑ l, (a.splitting x l).factor • φ x l
  have eval (ν : T →ₗ[ℂ] ℂ) : ν test = a.auxiliary r t (fun x l => ν (φ x l)) := by
    simp only [test, auxiliary, map_sum, map_smul, smul_eq_mul]
  have hz : δ test = 0 := locality test fun ν hν => (eval ν).trans (vanishing ν hν)
  rw [eval] at hz
  refine Eq.trans ?_ hz
  unfold auxiliary
  refine Finset.sum_congr rfl fun x hx => congrArg (_ * ·) ?_
  refine Finset.sum_congr rfl fun l _ => ?_
  exact congrArg ((a.splitting x l).factor * ·) (realize x (Finset.mem_filter.mp hx).2 l).symm

private theorem zero [DecidableEq V] (n : ℕ)
    (h : ∀ r (x : s.Fixed), RegularReduction.{u,v,w} a r (a.label r x) n) :
    a.approximant n = 0 := by
  unfold approximant
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun r _ => ?_
  have hmem : ∀ x ∈ (Finset.univ : Finset s.Fixed),
      a.label r x ∈ Finset.univ.image (a.label r) := fun x hx => Finset.mem_image_of_mem _ hx
  rw [← Finset.sum_fiberwise_of_maps_to (g := a.label r) hmem]
  refine Finset.sum_eq_zero fun t ht => ?_
  obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp ht
  simpa only [auxiliary, Finset.mul_sum] using a.auxiliary_zero r _ n (h r x)

end ArchimedeanExpansion

/-- The local limits give convergence, while the regular tests give eventual vanishing. -/
theorem archimedeanDescent : ArchimedeanDescentStatement.{u,v,w} := by
  intro F _ _ W _ _ s _ V _ _ a
  refine ⟨a.limit, fun h => ?_⟩
  have hz : ∀ᶠ n in atTop, a.approximant n = 0 := by
    have hall : ∀ᶠ n in atTop, ∀ r (x : s.Fixed),
        ArchimedeanExpansion.RegularReduction.{u,v,w} a r (a.label r x) n :=
      eventually_all.mpr fun r => eventually_all.mpr (h r)
    exact hall.mono fun n hn => a.zero n hn
  exact ⟨hz, tendsto_nhds_unique_of_eventuallyEq a.limit tendsto_const_nhds hz⟩

end Langlands.Stabilization.Descent
