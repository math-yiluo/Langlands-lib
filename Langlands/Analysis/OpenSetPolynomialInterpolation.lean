import Langlands.Analysis.RealPolynomialNonvanishing
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.RingTheory.MvPolynomial.Basic

/-! # Finite interpolation on a real open set -/

noncomputable section

set_option autoImplicit false

open Set

namespace Langlands.Analysis

universe u

/-- Every nonempty open set of real coordinate vectors supplies a fixed set of
interpolation nodes for complex polynomials of bounded total degree. -/
def OpenSetPolynomialInterpolationStatement : Prop :=
  ∀ (σ : Type u) [Finite σ] (d : ℕ) (s : Set (σ → ℝ)),
    IsOpen s → s.Nonempty →
    ∃ (n : ℕ) (a : Fin n → σ → ℝ) (q : Fin n → MvPolynomial σ ℂ),
      (∀ j, a j ∈ s) ∧ ∀ p : MvPolynomial σ ℂ, p.totalDegree ≤ d →
        p = ∑ j, p.eval (fun i => (a j i : ℂ)) • q j

theorem openSetPolynomialInterpolation : OpenSetPolynomialInterpolationStatement.{u} := by
  classical
  intro σ _ d s hs hne
  let V := MvPolynomial.restrictTotalDegree σ ℂ d
  let ev (a : s) : Module.Dual ℂ V :=
    { toFun := fun p => p.val.eval fun i => (a.val i : ℂ)
      map_add' := fun p q => map_add (MvPolynomial.eval _) p.val q.val
      map_smul' := fun c p => by simp [MvPolynomial.smul_eq_C_mul] }
  have hker : ⨅ a : s, LinearMap.ker (ev a) = ⊥ := by
    apply bot_unique
    intro p hp
    rw [Submodule.mem_bot]
    apply Subtype.ext
    by_contra h
    obtain ⟨a, ha, hval⟩ := (dense_realPolynomialNonvanishing p.val h).inter_open_nonempty s hs hne
    exact hval ((Submodule.mem_iInf _).mp hp ⟨a, ha⟩)
  have hspan : Submodule.span ℂ (range ev) = ⊤ := by
    apply top_unique
    intro f _
    apply FiniteDimensional.mem_span_of_iInf_ker_le_ker (L := ev)
    rw [hker]
    exact bot_le
  have hfg : (Submodule.span ℂ (range ev)).FG := hspan ▸ Module.Finite.fg_top
  obtain ⟨S, hsub, hS⟩ := (Submodule.fg_span_iff_fg_span_finset_subset _).mp hfg
  choose nodes hnodes using fun j : S => hsub j.property
  let E : V →ₗ[ℂ] S → ℂ := LinearMap.pi fun j => j.val
  have hE : LinearMap.ker E = ⊥ := by
    apply bot_unique
    intro p hp
    rw [← hker]
    refine (Submodule.mem_iInf _).mpr fun a => LinearMap.mem_ker.mpr ?_
    have ha_mem : ev a ∈ Submodule.span ℂ (↑S : Set (Module.Dual ℂ V)) := by
      rw [← hS]
      exact Submodule.subset_span (mem_range_self _)
    refine Submodule.span_induction (p := fun f _ => f p = 0) ?_ ?_ ?_ ?_ ha_mem
    · exact fun f hf => congrFun (LinearMap.mem_ker.mp hp) ⟨f, hf⟩
    · simp
    · intro f g _ _ hf hg
      simp [hf, hg]
    · intro c f _ hf
      simp [hf]
  obtain ⟨A, hA⟩ := E.exists_leftInverse_of_injective hE
  let e := (Fintype.equivFin S).symm
  refine ⟨Fintype.card S, fun j => (nodes (e j)).val,
    fun j => (A (Pi.single (e j) 1)).val, fun j => (nodes (e j)).property, ?_⟩
  intro p hp
  let v : V := ⟨p, (MvPolynomial.mem_restrictTotalDegree σ d p).mpr hp⟩
  have hv : A (E v) = v := LinearMap.congr_fun hA v
  have hexpand : (∑ j : S, (E v j) • Pi.single j (1 : ℂ)) = E v := by
    funext j
    rw [Finset.sum_apply, Finset.sum_eq_single j]
    · simp
    · intro i _ hi
      simp [Pi.single_eq_of_ne hi.symm]
    · simp
  have hv' : (∑ j : S, (E v j) • A (Pi.single j 1)) = v := by
    simpa only [map_sum, map_smul, hv] using congrArg (fun w => A w) hexpand
  calc
    p = ∑ j : S, (E v j) • (A (Pi.single j 1)).val := by
      simpa only [map_sum, map_smul, Submodule.subtype_apply] using
        congrArg (fun w : V => V.subtype w) hv'.symm
    _ = ∑ j : Fin (Fintype.card S), (E v (e j)) • (A (Pi.single (e j) 1)).val :=
      (e.sum_comp _).symm
    _ = _ := Finset.sum_congr rfl fun j _ =>
      congrArg (fun c : ℂ => c • (A (Pi.single (e j) 1)).val)
        (LinearMap.congr_fun (hnodes (e j)) v).symm

end Langlands.Analysis
