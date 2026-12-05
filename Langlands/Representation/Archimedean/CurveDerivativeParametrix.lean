import Langlands.Representation.Archimedean.OneParameterParametrix

/-! # The one-parameter parametrix for vectors with prescribed derivatives along curves

`OneParameterParametrix.exists_sum_integral_curveProd_of_hasDerivAt` is the expansion of
`OneParameterParametrix.exists_sum_integral_curveProd` for a family of vectors `e w` whose orbits
along each one-parameter subgroup `γ i` are differentiable with derivative the orbit of `e (D i w)`.
No smoothness of the full orbit map and no Lie group structure are assumed. See
`CurveDerivativeParametrix.md`. -/

noncomputable section

open MeasureTheory Set
open scoped Topology

set_option autoImplicit false

namespace Langlands.Archimedean.OneParameterParametrix

universe uG uV uW

/-- Along a one-parameter subgroup `γ` of a group acting by continuous linear operators, a
derivative of the orbit `t ↦ π(γ t) v` at `0` gives the derivative at every time:
`d/dt π(γ t) v = π(γ s) v'` at `t = s` when `v'` is the derivative at `0`. -/
theorem hasDerivAt_orbit_of_hasDerivAt_zero {G : Type uG} [Monoid G] {V : Type uV}
    [NormedAddCommGroup V] [NormedSpace ℂ V] (π : G →* (V →L[ℂ] V)) {γ : ℝ → G}
    (hγ : ∀ s t, γ (s + t) = γ s * γ t) {v v' : V}
    (h : HasDerivAt (fun t => π (γ t) v) v' 0) (s : ℝ) :
    HasDerivAt (fun t => π (γ t) v) (π (γ s) v') s := by
  have hL := ((π (γ s)).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt (0 : ℝ) h
  have hL' : HasDerivAt (((π (γ s)).restrictScalars ℝ) ∘ fun t => π (γ t) v)
      (((π (γ s)).restrictScalars ℝ) v') (s - s) := by
    rwa [sub_self]
  convert hL'.comp_sub_const s s using 1
  · funext t
    change π (γ t) v = π (γ s) (π (γ (t - s)) v)
    rw [← mul_apply_eq_comp, ← map_mul, ← hγ, add_sub_cancel]
  · rfl

variable {G : Type uG} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {V : Type uV} [NormedAddCommGroup V] [NormedSpace ℂ V] [CompleteSpace V]

/-- **The expansion along finitely many one-parameter subgroups, for prescribed derivatives.**
Let `γ₀, …, γ_{m-1}` be continuous one-parameter subgroups of `G`, `π` a strongly continuous
representation on a complex Banach space `V`, `e : W → V` a family of vectors and `D i : W → W`
operators such that `s ↦ π(γ i s) (e w)` has derivative `π(γ i s) (e (D i w))` at every `s`. For
`ε > 0` there are finitely many words `word j` in the indices and continuous kernels `K j` on `ℝᵐ`
supported in the closed `ε`-ball such that every `w` satisfies
`e w = ∑ⱼ ∫ K j t • π(γ₀(t₀) ⋯ γ_{m-1}(t_{m-1})) (e (D^{word j} w)) dt`, where `D^{[i₁, …, iₖ]}`
is `D i₁ ∘ ⋯ ∘ D iₖ`. The words and kernels do not depend on `w`. -/
theorem exists_sum_integral_curveProd_of_hasDerivAt (π : G →* (V →L[ℂ] V))
    (hπ : ∀ v, Continuous fun g => π g v) {W : Type uW} (e : W → V) {ε : ℝ} (hε : 0 < ε) :
    ∀ {m : ℕ} (γ : Fin m → ℝ → G) (D : Fin m → W → W), (∀ i, Continuous (γ i)) →
      (∀ i s t, γ i (s + t) = γ i s * γ i t) →
      (∀ i w s, HasDerivAt (fun s => π (γ i s) (e w)) (π (γ i s) (e (D i w))) s) →
      ∃ (N : ℕ) (word : Fin N → List (Fin m)) (K : Fin N → (Fin m → ℝ) → ℂ),
        (∀ j, Continuous (K j) ∧ tsupport (K j) ⊆ Metric.closedBall 0 ε) ∧
        ∀ w, e w = ∑ j, ∫ t, K j t • π (curveProd γ t) (e ((word j).foldr D w))
  | 0, γ, D, _, _, _ => by
    refine ⟨1, fun _ => [], fun _ _ => 1, fun _ => ⟨continuous_const, fun t _ => ?_⟩,
      fun w => ?_⟩
    · rw [Subsingleton.elim t 0]; exact Metric.mem_closedBall_self hε.le
    · have hv : (volume : Measure (Fin 0 → ℝ)).real univ = 1 := by
        simp [Measure.real, MeasureTheory.volume_pi]
      simp [curveProd_zero, hv]
  | m + 1, γ, D, hγc, hγm, hD => by
    obtain ⟨N, word, K, hK, hid⟩ :=
      exists_sum_integral_curveProd_of_hasDerivAt π hπ e hε (Fin.tail γ) (fun i => D i.succ)
        (fun i => hγc i.succ) (fun i => hγm i.succ) (fun i => hD i.succ)
    let a : ℝ → ℂ := fun s => (secondKernel ε s : ℂ)
    let b : ℝ → ℂ := fun s => (zerothKernel ε s : ℂ)
    have ha : Continuous a := Complex.continuous_ofReal.comp (continuous_secondKernel ε)
    have hb : Continuous b := Complex.continuous_ofReal.comp (continuous_zerothKernel ε)
    have has : tsupport a ⊆ Icc (-ε) ε :=
      (tsupport_comp_subset Complex.ofReal_zero _).trans (tsupport_secondKernel_subset hε)
    have hbs : tsupport b ⊆ Icc (-ε) ε :=
      (tsupport_comp_subset Complex.ofReal_zero _).trans (tsupport_zerothKernel_subset hε)
    refine ⟨N + N, Fin.append (fun j => (word j).map Fin.succ ++ [0, 0])
        (fun j => (word j).map Fin.succ),
      Fin.append (fun j t => a (t 0) * K j (Fin.tail t)) (fun j t => b (t 0) * K j (Fin.tail t)),
      ?_, ?_⟩
    · intro j
      refine Fin.addCases (fun j => ?_) (fun j => ?_) j
      · simp only [Fin.append_left]
        exact ⟨(ha.comp (continuous_apply 0)).mul ((hK j).1.comp
            (continuous_pi fun i => continuous_apply i.succ)),
          Langlands.Analysis.DixmierMalliavin.tsupport_cons_kernel hε.le has (hK j).2⟩
      · simp only [Fin.append_right]
        exact ⟨(hb.comp (continuous_apply 0)).mul ((hK j).1.comp
            (continuous_pi fun i => continuous_apply i.succ)),
          Langlands.Analysis.DixmierMalliavin.tsupport_cons_kernel hε.le hbs (hK j).2⟩
    · intro w
      have hγ00 : γ 0 0 = 1 := by
        have h := hγm 0 0 0
        rw [add_zero] at h
        exact left_eq_mul.mp h
      have h1D := eq_integral_secondKernel_add (V := V) hε
        (F := fun s => π (γ 0 s) (e w)) (F' := fun s => π (γ 0 s) (e (D 0 w)))
        (F'' := fun s => π (γ 0 s) (e (D 0 (D 0 w))))
        (hD 0 w) (hD 0 (D 0 w)) ((hπ (e (D 0 (D 0 w)))).comp (hγc 0))
      simp only [hγ00, map_one, one_apply_eq_self] at h1D
      have hcoe : ∀ (r : ℝ) (x : V), r • x = (r : ℂ) • x := fun r x =>
        (Complex.coe_smul r x).symm
      simp_rw [hcoe] at h1D
      rw [Fin.sum_univ_add]
      simp only [Fin.append_left, Fin.append_right]
      have e₂ := hid (D 0 (D 0 w))
      have e₀ := hid w
      have step₂ := integral_smul_sum_integral_cons π hπ γ hγc hε.le ha has (fun j => (hK j).1)
        (fun j => (hK j).2) (fun j => e ((word j).foldr (fun i => D i.succ) (D 0 (D 0 w))))
      have step₀ := integral_smul_sum_integral_cons π hπ γ hγc hε.le hb hbs (fun j => (hK j).1)
        (fun j => (hK j).2) (fun j => e ((word j).foldr (fun i => D i.succ) w))
      rw [← e₂] at step₂
      rw [← e₀] at step₀
      have happ : ∀ j, ((word j).map Fin.succ ++ [0, 0]).foldr D w =
          (word j).foldr (fun i => D i.succ) (D 0 (D 0 w)) := fun j => by
        rw [List.foldr_append, List.foldr_map]
        rfl
      have happ' : ∀ j, ((word j).map Fin.succ).foldr D w =
          (word j).foldr (fun i => D i.succ) w := fun j => by
        rw [List.foldr_map]
      simp only [happ, happ']
      rw [← step₂, ← step₀]
      exact h1D

end Langlands.Archimedean.OneParameterParametrix
