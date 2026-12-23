import Langlands.Endoscopy.GenericIntertwining.Jacquet
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.Analysis.Analytic.Constructions

/-! # Analytic testing on a finite span of compact restrictions -/

noncomputable section
open Filter
open scoped Topology

namespace Langlands.Endoscopy.GenericIntertwining

universe u v

namespace CompactTesting

variable {K : Type u} {V : Type v} [AddCommGroup V] [Module ℂ V]

/-- On a finite-dimensional space of functions, testing analyticity by
linear forms at each point suffices to test by any linear form. -/
theorem analytic_dual (W : Submodule ℂ (K → V)) [FiniteDimensional ℂ W] (f : ℂ → W)
    (h : ∀ (k : K) (l : Module.Dual ℂ V), AnalyticAt ℂ (fun z => l ((f z).val k)) 0)
    (l : Module.Dual ℂ W) : AnalyticAt ℂ (fun z => l (f z)) 0 := by
  let T : Submodule ℂ (Module.Dual ℂ W) :=
    { carrier := {p | AnalyticAt ℂ (fun z => p (f z)) 0}
      zero_mem' := analyticAt_const
      add_mem' := fun {_ _} hp hq => AnalyticAt.add hp hq
      smul_mem' := fun c _ hp => (analyticAt_const (v := c)).mul hp }
  have ht : T.dualCoannihilator = ⊥ := by
    apply eq_bot_iff.mpr
    intro w hw
    change w = 0
    apply Subtype.ext
    funext k
    apply (Module.forall_dual_apply_eq_zero_iff ℂ _).mp
    intro p
    let e : (K → V) →ₗ[ℂ] V := LinearMap.proj k
    exact (Submodule.mem_dualCoannihilator w).mp hw
      ((p.comp e).comp W.subtype) (h k p)
  have he : T = ⊤ := by
    rw [← Subspace.dualCoannihilator_dualAnnihilator_eq (W := T), ht,
      Submodule.dualAnnihilator_bot]
  show l ∈ T
  rw [he]
  exact Submodule.mem_top

/-- Allow the family to lie in the finite span only near the origin. -/
theorem analytic_pairing (W : Submodule ℂ (K → V)) [FiniteDimensional ℂ W]
    (f : ℂ → K → V) (hf : ∀ᶠ z in 𝓝 (0 : ℂ), f z ∈ W)
    (h : ∀ (k : K) (l : Module.Dual ℂ V), AnalyticAt ℂ (fun z => l (f z k)) 0)
    (L : ℂ → Module.Dual ℂ (K → V))
    (hL : ∀ w ∈ W, AnalyticAt ℂ (fun z => L z w) 0) : AnalyticAt ℂ (fun z => L z (f z)) 0 := by
  let g (z : ℂ) := W.subtype.leftInverse (f z)
  have hg : (fun z => (g z).val) =ᶠ[𝓝 (0 : ℂ)] f := by
    filter_upwards [hf] with z hz
    exact congrArg W.subtype (LinearMap.leftInverse_apply_of_inj W.ker_subtype (⟨f z, hz⟩ : W))
  have ha (p : Module.Dual ℂ W) := analytic_dual W g (fun k l =>
    (h k l).congr (hg.symm.mono fun _ e => congrArg (fun x => l (x k)) e)) p
  let B := Module.finBasis ℂ W
  have he (z : ℂ) : L z (g z).val = ∑ i, B.coord i (g z) * L z (B i).val := by
    have hb := congrArg (fun x : W => L z x.val) (B.sum_repr (g z))
    simpa only [Submodule.coe_sum, Submodule.coe_smul_of_tower, map_sum, map_smul,
      smul_eq_mul, Module.Basis.coord_apply] using hb.symm
  apply AnalyticAt.congr (f := fun z => L z (g z).val) _
  · exact hg.mono fun z e => congrArg (L z) e
  simp_rw [he]
  exact Finset.analyticAt_fun_sum _ fun i _ => (ha (B.coord i)).mul (hL _ (B i).property)

end CompactTesting

namespace Parabolic

variable {G : Type u} [Group G] [TopologicalSpace G] [LocallyCompactSpace G]
    [NonarchimedeanGroup G] {V : Type v} [AddCommGroup V] [Module ℂ V]
    (D : Parabolic G) (K : Subgroup G)

/-- Restriction into a common function space, without changing the inducing carrier. -/
def restrictTo (σ : Representation ℂ D.M V) : D.sections σ →ₗ[ℂ] (K → V) where
  toFun f k := D.eval σ f k.val
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem restrictTo_injective (hiw : ∀ g : G, ∃ (p : D.P) (k : K), g = p.val * k.val)
    (σ : Representation ℂ D.M V) : Function.Injective (D.restrictTo K σ) := by
  intro f g h
  apply Subtype.ext
  apply Subtype.ext
  funext x
  obtain ⟨p, k, rfl⟩ := hiw x
  exact (f.val.property p k.val).trans ((congrArg
    (twist D.half.toMonoidHom (σ.comp D.split.projection) p) (congrFun h k)).trans
      (g.val.property p k.val).symm)

/-- Analyticity on flat sections extends to a family with analytic compact
values that lies in a fixed finite flat span on a punctured neighborhood.
Its value at zero may be included using a separate flat lift. -/
theorem analyticAt_of_flat_span (τ : ℂ → Representation ℂ D.M V)
    (hiw : ∀ g : G, ∃ (p : D.P) (k : K), g = p.val * k.val)
    (Ω : ∀ z, Module.Dual ℂ (D.sections (τ z)))
    (hΩ : ∀ f : ∀ z, D.sections (τ z), Flat D K τ f →
      AnalyticAt ℂ (fun z => Ω z (f z)) 0)
    (hlift : ∀ f₀ : D.sections (τ 0), ∃ f : ∀ z, D.sections (τ z), Flat D K τ f ∧ f 0 = f₀)
    (r : ∀ z, D.sections (τ z))
    (hr : ∀ (k : K) (l : Module.Dual ℂ V),
      AnalyticAt ℂ (fun z => l (D.eval (τ z) (r z) k.val)) 0)
    {n : ℕ} (g : Fin n → ∀ z, D.sections (τ z)) (hg : ∀ i, Flat D K τ (g i))
    (hspan : ∀ᶠ z in 𝓝[≠] (0 : ℂ), ∃ c : Fin n → ℂ, r z = ∑ i, c i • g i z) :
    AnalyticAt ℂ (fun z => Ω z (r z)) 0 := by
  let R z := D.restrictTo K (τ z)
  let L z := (Ω z).comp (R z).leftInverse
  have he (z : ℂ) (f : D.sections (τ z)) : L z (R z f) = Ω z f :=
    congrArg (Ω z) (LinearMap.leftInverse_apply_of_inj
      (LinearMap.ker_eq_bot.mpr (D.restrictTo_injective K hiw _)) f)
  have hflat (f : ∀ z, D.sections (τ z)) (hf : Flat D K τ f) (z : ℂ) :
      R z (f z) = R 0 (f 0) := funext fun k => hf z k.val k.property
  have hgen (f : ∀ z, D.sections (τ z)) (hf : Flat D K τ f) :
      AnalyticAt ℂ (fun z => L z (R 0 (f 0))) 0 := by
    apply (hΩ f hf).congr
    exact Eventually.of_forall fun z => (he z (f z)).symm.trans (congrArg (L z) (hflat f hf z))
  let S := insert (R 0 (r 0)) (Set.range fun i => R 0 (g i 0))
  let W := Submodule.span ℂ S
  have : FiniteDimensional ℂ W := FiniteDimensional.span_of_finite ℂ
    ((Set.finite_range _).insert _)
  have hw : ∀ᶠ z in 𝓝 (0 : ℂ), R z (r z) ∈ W := by
    filter_upwards [eventually_nhdsWithin_iff.mp hspan] with z hz
    by_cases h : z = 0
    · subst z
      exact Submodule.subset_span (Set.mem_insert _ _)
    obtain ⟨c, hc⟩ := hz h
    rw [hc, map_sum]
    apply Submodule.sum_mem
    intro i _
    rw [map_smul, hflat _ (hg i)]
    exact W.smul_mem _ (Submodule.subset_span (Set.mem_insert_of_mem _ ⟨i, rfl⟩))
  have hL : ∀ w ∈ W, AnalyticAt ℂ (fun z => L z w) 0 := by
    intro w h
    induction h using Submodule.span_induction with
    | mem w hw =>
      rcases hw with rfl | ⟨i, rfl⟩
      · obtain ⟨f, hf, h₀⟩ := hlift (r 0)
        rw [← h₀]
        exact hgen f hf
      · exact hgen _ (hg i)
    | zero => simp only [map_zero]; exact analyticAt_const
    | add a b _ _ ha hb => simp only [map_add]; exact ha.add hb
    | smul c a _ ha =>
      simp only [map_smul, smul_eq_mul]
      exact (analyticAt_const (v := c)).mul ha
  simpa only [he] using CompactTesting.analytic_pairing W (fun z => R z (r z)) hw hr L hL

end Parabolic
end Langlands.Endoscopy.GenericIntertwining
