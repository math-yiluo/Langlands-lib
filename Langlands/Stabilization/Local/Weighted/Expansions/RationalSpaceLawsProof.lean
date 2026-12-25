import Langlands.Stabilization.Local.Weighted.Expansions.RationalSpaceLaws
import Langlands.Stabilization.Local.Weighted.Expansions.PowerChartProof
import Langlands.Stabilization.Local.Weighted.Expansions.RigidityProof
import Langlands.Stabilization.Local.Weighted.Expansions.LatticeLawsProof
import Langlands.Stabilization.Local.Weighted.Expansions.BasisSumLawsProof

/-! # Transport of rational logarithmic products and class sums -/

open Filter Topology Langlands.LocalField Langlands.Endoscopy.Weighted.LogGerm

namespace Langlands.Stabilization.Local.Weighted.Expansions

universe u

/-- A common power chart transports every class, including its weighted sums. -/
theorem rationalSpaceLaws : RationalSpaceLawsStatement.{u} := by
  classical
  intro F _ _ _ _ _ I _ N hN
  let P := fun t : Torus F I => t ^ N
  let A := residueNormalizedAbsoluteValue F
  obtain ⟨hm, _, ⟨e, he⟩, heval, hrad, hsave⟩ := powerChart F I N hN
  have hprod {ι : Type} (D : Finset ι) (m : ι → I → ℤ) :
      e (germ F I (fun t => ∏ i ∈ D, rationalLog F N (m i) t)) =
        germ F I (fun t => ∏ i ∈ D, (Real.log (A
          ((eval (m i) t : F) - (eval (m i) t : F)⁻¹)) : ℂ)) := by
    rw [he]
    apply Germ.coe_eq.mpr
    apply mem_inf_of_left
    filter_upwards [(eventually_all_finset D).mpr (fun i _ => heval (m i))] with t ht
    apply Finset.prod_congr rfl
    intro i hi
    unfold rationalLog rationalBase rootBase
    rw [ht i hi]
  have hspace (S : Finset (I → ℤ)) (n : ℕ) (J : Submodule ℤ (I → ℤ)) :
      (rationalU F N S n J).map e.toLinearMap = U F S n J := by
    rw [rationalU, U, representatives, Submodule.map_span, Submodule.map_span]
    congr 1
    ext g
    constructor
    · rintro ⟨_, ⟨m, hp, hl, rfl⟩, rfl⟩
      exact ⟨_, ⟨m, hp, hl, rfl⟩, (hprod Finset.univ m).symm⟩
    · rintro ⟨_, ⟨m, hp, hl, rfl⟩, rfl⟩
      exact ⟨_, ⟨m, hp, hl, rfl⟩, hprod Finset.univ m⟩
  refine ⟨e, he, ?_⟩
  intro S n J
  obtain ⟨_, hz, hfin, hrest⟩ := germSpace F I S
  have hinj := Submodule.map_injective_of_injective (f := e.toLinearMap) e.injective
  refine ⟨hspace S n J, ?_, ?_, ?_, ?_, ?_⟩
  · intro b
    have hsum : e (germ F I (rationalClassSum F N S n J b)) = germ F I (classSum F S n J b) := by
      rw [rationalClassSum, classSum, map_sum, map_sum, map_sum]
      refine Finset.sum_congr rfl fun D _ => ?_
      rw [map_smul, map_smul, map_smul]
      exact congrArg (fun g => (b D : ℂ) • g) (hprod D id)
    refine ⟨?_, hsum⟩
    have hu : germ F I (classSum F S n J b) ∈ U F S n J :=
      ⟨_, classSum_mem F S n J b, rfl⟩
    rw [← hspace, ← hsum] at hu
    obtain ⟨x, hx, heq⟩ := hu
    exact (e.injective heq) ▸ hx
  · have hf : FiniteDimensional ℂ ((rationalU F N S n J).map e.toLinearMap) := by
      rw [hspace]
      exact hfin n J
    exact Module.Finite.equiv ((rationalU F N S n J).equivMapOfInjective e.toLinearMap
      e.injective).symm
  · intro K hK
    apply hinj
    rw [hspace, hspace, hrest n J K hK]
  · apply hinj
    rw [hspace, hz, Submodule.map_span, Set.image_singleton]
    have h1 : e.toLinearMap 1 = 1 := he 1
    rw [h1]
  · rintro hS hn hJ d hd ⟨C, hC, hbound⟩ f hf c hc
    obtain ⟨hd', hsave'⟩ := hsave d hd
    have hb : ∃ C' : ℝ, 0 < C' ∧ ∀ᶠ t in 𝓝 1, (d ∘ P) t ≤ C' * coordinateRadius t := by
      refine ⟨C * A (N : F), mul_pos hC (A.pos (by exact_mod_cast hN.ne')), ?_⟩
      have hp : Tendsto P (𝓝 1) (𝓝 1) := hm.le
      filter_upwards [hp.eventually hbound, hrad] with t ht hr
      simpa only [Function.comp_apply, P, hr, mul_assoc] using ht
    have hu : germ F I (f ∘ P) ∈ U F S n J := by
      rw [← hspace]
      exact ⟨_, hf, he f⟩
    obtain ⟨hzero, hc'⟩ := classSeparation F I S hS (d ∘ P) hd' hb n hn J hJ (f ∘ P) hu c
      ((hsave' S f (fun _ => c)).mp hc)
    refine ⟨e.injective ?_, hc'⟩
    rw [he, map_zero]
    exact hzero

end Langlands.Stabilization.Local.Weighted.Expansions
