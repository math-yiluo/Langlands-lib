import Langlands.Stabilization.Ordinary.Local.CompoundGermDescent
import Langlands.Endoscopy.Weighted.OrbitalGermProof

/-! # Descent of finite products by successive local testing -/

noncomputable section
open Filter Langlands.Endoscopy.SimultaneousTransfer
open Langlands.Endoscopy.Weighted.OrbitalGerm
set_option autoImplicit false

universe u v w z

namespace Langlands.Stabilization.Ordinary.Local

theorem compoundGermDescent : CompoundGermDescentStatement.{u,v,w,z} := by
  classical
  intro V _ A L R hd K _ d f P regular singular
  have full : singular → ∀ᶠ i in Filter.pi L, regular i = 0 := by
    intro hs
    choose g hg using fun v => exists_germ (A v) (L v)
    have agree : ∀ v, ∀ᶠ i in L v, ∀ k, g v ((A v).eval i) (f k v) =
        (A v).eval i (f k v) := fun v => eventually_all.mpr fun k => (hg v).2 (f k v)
    filter_upwards [Filter.eventually_pi agree] with i hi
    refine Eq.trans ?_ (hs (fun v => g v ((A v).eval (i v))) (fun v => (hg v).1 ⟨_, rfl⟩))
    refine Finset.sum_congr rfl fun k _ => congrArg (d k * ·) ?_
    exact Finset.prod_congr rfl fun v _ => (hi v k).symm
  refine ⟨⟨?_, fun hs => (full hs).mono fun _ hi _ => hi⟩, full⟩
  intro hreg
  obtain ⟨I, -, U, hU, hsub⟩ := Filter.mem_pi.mp hreg
  have mixed (s : Finset V) : ∀ x : ∀ v, Dist (A v),
      (∀ v ∈ s, x v ∈ geometricAt (A v) (L v)) →
      (∀ v ∉ s, ∃ i ∈ U v ∩ R v, x v = (A v).eval i) → P x = 0 := by
    induction s using Finset.induction_on with
    | empty =>
      intro x _ he
      choose i hi hx using fun v => he v (Finset.notMem_empty v)
      rw [funext hx]
      exact hsub (show i ∈ I.pi U from fun v _ => (hi v).1) (fun v => (hi v).2)
    | @insert v s hv ih =>
      intro x hx he
      let y := ∑ k, (d k * ∏ w ∈ Finset.univ.erase v, x w (f k w)) • f k v
      have slice (τ : Dist (A v)) : P (Function.update x v τ) = τ y := by
        unfold y
        rw [map_sum]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ v), Function.update_self,
          map_smul, smul_eq_mul, mul_assoc]
        apply congrArg (d k * ·)
        apply congrArg (· * τ (f k v))
        refine Finset.prod_congr rfl fun w hw => ?_
        rw [Function.update_of_ne (Finset.mem_erase.mp hw).1]
      have hy : y ∈ vanishing (A v) (L v) := by
        apply hd v
        filter_upwards [hU v] with i hi hRi
        rw [← slice]
        apply ih
        · intro w hw
          rw [Function.update_of_ne (show w ≠ v from fun h => hv (h ▸ hw))]
          exact hx w (Finset.mem_insert_of_mem hw)
        · intro w hw
          by_cases h : w = v
          · subst w
            exact ⟨i, ⟨hi, hRi⟩, Function.update_self ..⟩
          rw [Function.update_of_ne h]
          exact he w (by simp [h, hw])
      have hk := (Submodule.mem_dualAnnihilator (x v)).mp (hx v (Finset.mem_insert_self ..)) y hy
      simpa only [Function.update_eq_self] using (slice (x v)).trans hk
  intro δ hδ
  exact mixed Finset.univ δ (fun v _ => hδ v) (fun v hv => (hv (Finset.mem_univ v)).elim)

end Langlands.Stabilization.Ordinary.Local
