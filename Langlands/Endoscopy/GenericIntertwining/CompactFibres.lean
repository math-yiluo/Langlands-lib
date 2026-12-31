import Langlands.Endoscopy.GenericIntertwining.AdjacentSpecialization
import Langlands.Endoscopy.GenericIntertwining.UnramifiedComparison

/-! # Continuing compact-picture identities along fibres of a weight -/

noncomputable section
open Filter Topology
namespace Langlands.Endoscopy.GenericIntertwining.LeviParabolic

variable {Λ : Type*} [NormedAddCommGroup Λ] [NormedSpace ℂ Λ]
    {p : Λ →L[ℂ] ℂ} {γ : ℂ → Λ}

/-- Interpolate from the identity to projection along a fibre. The initial
neighborhood need not meet the chosen section of the projection. -/
private theorem project_test (hγ : AnalyticOnNhd ℂ γ Set.univ) (hp : ∀ z, p (γ z) = z)
    {d n a : Λ → ℂ} (hd : AnalyticOnNhd ℂ d Set.univ) (hn : AnalyticOnNhd ℂ n Set.univ)
    (he : ∀ s, d s ≠ 0 → d s * a s = n s) {t : Λ}
    (hc : ∀ᶠ x : Λ × Λ in 𝓝 (t, t), p x.1 = p x.2 → a x.1 = a x.2)
    (s : Λ) (hs : d s ≠ 0) (ht : d (γ (p s)) ≠ 0) : a s = a (γ (p s)) := by
  let u (x : Λ × ℂ) := x.1 + x.2 • (γ (p x.1) - x.1)
  have hu : AnalyticOnNhd ℂ u Set.univ := fun x _ => analyticAt_fst.add
    (analyticAt_snd.smul (((hγ _ trivial).comp ((p.analyticAt _).comp analyticAt_fst)).sub
      analyticAt_fst))
  have h₀ : Tendsto (fun x : Λ × ℂ => (x.1, u x)) (𝓝 (t, 0)) (𝓝 (t, t)) := by
    simpa [u] using (continuous_fst.prodMk hu.continuous).tendsto (t, 0)
  have h₁ : AnalyticOnNhd ℂ (fun x : Λ × ℂ => d x.1) Set.univ :=
    fun _ _ => (hd _ trivial).comp analyticAt_fst
  have h₂ : AnalyticOnNhd ℂ (fun x => d (u x)) Set.univ :=
    fun _ h => (hd _ trivial).comp (hu _ h)
  have h₃ : AnalyticOnNhd ℂ (fun x : Λ × ℂ => n x.1) Set.univ :=
    fun _ _ => (hn _ trivial).comp analyticAt_fst
  have h₄ : AnalyticOnNhd ℂ (fun x => n (u x)) Set.univ :=
    fun _ h => (hn _ trivial).comp (hu _ h)
  have eq : (fun x : Λ × ℂ => d x.1 * d (u x) * (d (u x) * n x.1)) =
      (fun x => d x.1 * d (u x) * (d x.1 * n (u x))) := by
    apply ((h₁.mul h₂).mul (h₂.mul h₃)).eq_of_eventuallyEq ((h₁.mul h₂).mul (h₁.mul h₄))
      (z₀ := (t, 0))
    filter_upwards [h₀.eventually hc] with x hx
    have hx' : a x.1 = a (u x) := hx (by simp [u, hp])
    change d x.1 * d (u x) * (d (u x) * n x.1) = d x.1 * d (u x) * (d x.1 * n (u x))
    by_cases h : d x.1 * d (u x) = 0
    · rw [h, zero_mul, zero_mul]
    obtain ⟨h₅, h₆⟩ := mul_ne_zero_iff.mp h
    rw [← he _ h₅, ← he _ h₆, hx', mul_left_comm (d (u x))]
  have e := congrFun eq (s, 1)
  have hu₁ : u (s, 1) = γ (p s) := by simp [u]
  dsimp only at e
  rw [hu₁, ← he _ hs, ← he _ ht, mul_left_comm (d (γ (p s))) (d s)] at e
  exact mul_left_cancel₀ ht (mul_left_cancel₀ hs (mul_left_cancel₀ (mul_ne_zero hs ht) e))

variable {G : Type*} [Group G] [TopologicalSpace G] [LocallyCompactSpace G]
    [NonarchimedeanGroup G] {K M : Subgroup G} {P Q : LeviParabolic M}
    {V : Type*} [AddCommGroup V] [Module ℂ V]
    {π : Λ → Representation ℂ M V}
    {A : ∀ s, (P.toParabolic.ind (π s)).IntertwiningMap (Q.toParabolic.ind (π s))}

/-- Equality of the two outputs on the compact subgroup whenever the parameters
in a common initial neighborhood have equal weight. -/
def LocalFibres (P Q : LeviParabolic M) (K : Subgroup G) (π : Λ → Representation ℂ M V)
    (p : Λ →L[ℂ] ℂ) (A : ∀ s, (P.toParabolic.ind (π s)).IntertwiningMap (Q.toParabolic.ind (π s))) : Prop :=
  ∃ t, ∀ᶠ x : Λ × Λ in 𝓝 (t, t), p x.1 = p x.2 →
    ∀ f : ∀ s, P.toParabolic.sections (π s), P.Flat K π f →
      Q.toParabolic.restrictTo K (π x.1) (A x.1 (f x.1)) =
        Q.toParabolic.restrictTo K (π x.2) (A x.2 (f x.2))

/-- One generic set works for all flat inputs. No convergence hypothesis along
`γ` is needed. -/
theorem LocalFibres.project (h : P.LocalFibres Q K π p A) (hA : P.AlongCurve Q K π γ A)
    (hγ : AnalyticOnNhd ℂ γ Set.univ) (hp : ∀ z, p (γ z) = z) (b : Λ) :
    ∀ᶠ s in regularFilter b, ∀ f : ∀ s, P.toParabolic.sections (π s), P.Flat K π f →
      Q.toParabolic.restrictTo K (π s) (A s (f s)) =
        Q.toParabolic.restrictTo K (π (γ (p s))) (A (γ (p s)) (f (γ (p s)))) := by
  obtain ⟨t, hc⟩ := h
  obtain ⟨d, hd, hd₀, h⟩ := hA
  obtain ⟨z, hz⟩ := hd₀.exists
  have hd' : AnalyticOnNhd ℂ (fun s => d (γ (p s))) Set.univ :=
    fun _ _ => (hd _ trivial).comp ((hγ _ trivial).comp (p.analyticAt _))
  obtain ⟨ho, hdense⟩ := isOpen_dense_ne_zero hd ⟨γ z, hz⟩ hd' ⟨γ z, by simpa [hp]⟩
  filter_upwards [regularFilter.of_dense ho hdense] with s hs
  intro f hf
  obtain ⟨m, c, g, ha, hg, he⟩ := h f hf
  apply sub_eq_zero.mp
  apply (Module.forall_dual_apply_eq_zero_iff ℂ _).mp
  intro l
  rw [map_sub, sub_eq_zero]
  let a (x : Λ) := l (Q.toParabolic.restrictTo K (π x) (A x (f x)))
  let v (i : Fin m) := Q.toParabolic.restrictTo K (π 0) (g i 0)
  let n (x : Λ) := ∑ i, c i x * l (v i)
  have hn : AnalyticOnNhd ℂ n Set.univ := fun x hx =>
    Finset.analyticAt_fun_sum _ fun i _ => (ha i x hx).mul analyticAt_const
  refine project_test (a := a) hγ hp hd hn ?_ (t := t) ?_ s hs.1 hs.2
  · intro x hx
    change d x • l (Q.toParabolic.restrictTo K (π x) (A x (f x))) = _
    rw [← map_smul, ← map_smul, he x hx, map_sum, map_sum]
    apply Finset.sum_congr rfl
    intro i _
    have e : Q.toParabolic.restrictTo K (π x) (g i x) = v i := funext fun k => hg i x 0 _ k.2
    rw [map_smul, map_smul, e, smul_eq_mul]
  · exact hc.mono fun _ hx heq => congrArg l (hx heq f hf)

end Langlands.Endoscopy.GenericIntertwining.LeviParabolic
