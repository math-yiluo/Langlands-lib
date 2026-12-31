import Langlands.Endoscopy.GenericIntertwining.AdjacentSpecialization

/-! # Equivariance of a compact-picture extension -/

noncomputable section
open Filter Topology
open scoped Classical
namespace Langlands.Endoscopy.GenericIntertwining.LeviParabolic

variable {G : Type*} [Group G] [TopologicalSpace G] [LocallyCompactSpace G]
    [NonarchimedeanGroup G] {K M : Subgroup G} {P Q R : LeviParabolic M}
    {V : Type*} [AddCommGroup V] [Module ℂ V]
    {Λ : Type*} [NormedAddCommGroup Λ] [NormedSpace ℂ Λ]
    {π : Λ → Representation ℂ M V} {t : Λ}

/-- Finite analytic expansions on flat sections, for linear maps before
establishing equivariance. -/
def RegularOnFlat (P Q : LeviParabolic M) (K : Subgroup G) (π : Λ → Representation ℂ M V)
    (T : ∀ s, P.toParabolic.sections (π s) →ₗ[ℂ] Q.toParabolic.sections (π s)) (t : Λ) : Prop :=
  ∀ f : ∀ s, P.toParabolic.sections (π s), P.Flat K π f →
    ∃ (n : ℕ) (a : Fin n → Λ → ℂ) (g : Fin n → ∀ s, Q.toParabolic.sections (π s)),
      (∀ i, AnalyticAt ℂ (a i) t) ∧ (∀ i, Q.Flat K π (g i)) ∧
      ∀ᶠ s in 𝓝 t, T s (f s) = ∑ i, a i s • g i s

variable {T : ∀ s, P.toParabolic.sections (π s) →ₗ[ℂ] Q.toParabolic.sections (π s)}
    {B : ∀ s, Q.toParabolic.sections (π s) →ₗ[ℂ] R.toParabolic.sections (π s)}
    {f : ∀ s, P.toParabolic.sections (π s)}

theorem RegularOnFlat.test (h : P.RegularOnFlat Q K π T t) (hf : P.Flat K π f)
    (l : Module.Dual ℂ (K → V)) :
    AnalyticAt ℂ (fun s => l (Q.toParabolic.restrictTo K (π s) (T s (f s)))) t := by
  obtain ⟨n, a, g, ha, hg, he⟩ := h f hf
  let v (i : Fin n) := Q.toParabolic.restrictTo K (π t) (g i t)
  apply AnalyticAt.congr (f := fun s => ∑ i, a i s * l (v i))
  · exact Finset.analyticAt_fun_sum _ fun i _ => (ha i).mul analyticAt_const
  filter_upwards [he] with s hs
  rw [hs, map_sum, map_sum]
  apply Finset.sum_congr rfl
  intro i _
  have e : Q.toParabolic.restrictTo K (π s) (g i s) = v i := funext fun k => hg i s t _ k.2
  rw [map_smul, map_smul, e, smul_eq_mul]

theorem RegularOnFlat.test_comp (hB : Q.RegularOnFlat R K π B t) (hT : P.RegularOnFlat Q K π T t)
    (hf : P.Flat K π f) (l : Module.Dual ℂ (K → V)) :
    AnalyticAt ℂ (fun s => l (R.toParabolic.restrictTo K (π s) (B s (T s (f s))))) t := by
  obtain ⟨n, a, g, ha, hg, he⟩ := hT f hf
  apply AnalyticAt.congr (f := fun s => ∑ i, a i s *
    l (R.toParabolic.restrictTo K (π s) (B s (g i s))))
  · exact Finset.analyticAt_fun_sum _ fun i _ => (ha i).mul (hB.test (hg i) l)
  filter_upwards [he] with s hs
  simp only [hs, map_sum, map_smul, smul_eq_mul]

/-- Regularity of every group action in the compact picture. -/
def RegularTranslations (P : LeviParabolic M) (K : Subgroup G) (π : Λ → Representation ℂ M V) : Prop :=
  ∀ g : G, ∀ t, P.RegularOnFlat P K π (fun s => P.toParabolic.ind (π s) g) t

variable {A : ∀ s, (P.toParabolic.ind (π s)).IntertwiningMap (Q.toParabolic.ind (π s))}

theorem RegularOnFlat.intertwines (h : P.RegularOnFlat Q K π T t)
    (hP : P.RegularTranslations K π) (hQ : Q.RegularTranslations K π)
    (hf : P.HasFlatExtensions K π) (hi : ∀ g : G, ∃ (p : Q.P) (k : K), g = p.val * k.val)
    (he : ∃ᶠ s in 𝓝 t, T s = (A s).toLinearMap) (g : G) :
    (T t).comp (P.toParabolic.ind (π t) g) = (Q.toParabolic.ind (π t) g).comp (T t) := by
  apply LinearMap.ext
  intro v
  obtain ⟨u, hu, rfl⟩ := hf t v
  apply Q.toParabolic.restrictTo_injective K hi
  apply sub_eq_zero.mp
  apply (Module.forall_dual_apply_eq_zero_iff ℂ _).mp
  intro l
  rw [map_sub, sub_eq_zero]
  apply tendsto_nhds_unique_of_frequently_eq (h.test_comp (hP g t) hu l).continuousAt
    ((hQ g t).test_comp h hu l).continuousAt
  refine he.mono fun s hs => ?_
  rw [hs]
  exact congrArg (fun v => l (Q.toParabolic.restrictTo K (π s) v))
    (LinearMap.congr_fun ((A s).isIntertwining' g) (u s))

/-- Recover a family of genuine intertwiners from a linear extension which
agrees generically and has regular expansions at every point near the center. -/
theorem RegularEntry.of_linear (hT : ∀ᶠ s in 𝓝 t, P.RegularOnFlat Q K π T s)
    (hP : P.RegularTranslations K π) (hQ : Q.RegularTranslations K π)
    (hf : P.HasFlatExtensions K π) (hi : ∀ g : G, ∃ (p : Q.P) (k : K), g = p.val * k.val)
    (he : ∀ᶠ s in regularFilter t, T s = (A s).toLinearMap) : P.RegularEntry Q K π t A := by
  let good (s : Λ) := ∀ g : G, (T s).comp (P.toParabolic.ind (π s) g) =
    (Q.toParabolic.ind (π s) g).comp (T s)
  let F (s : Λ) : (P.toParabolic.ind (π s)).IntertwiningMap (Q.toParabolic.ind (π s)) :=
    if hs : good s then ⟨T s, hs⟩ else 0
  refine ⟨F, he.mono ?_, ?_⟩
  · intro s hs
    have h : good s := fun g => by rw [hs]; exact (A s).isIntertwining' g
    simp only [F, h, ↓reduceDIte]
    exact Representation.IntertwiningMap.ext hs
  obtain ⟨O, _, ho, he'⟩ := he
  have hg : ∀ᶠ s in 𝓝 t, good s := by
    filter_upwards [ho, hT] with s hs ht
    exact ht.intertwines (A := A) hP hQ hf hi ((mem_closure_iff_frequently.mp hs).mono he')
  intro u hu
  obtain ⟨n, a, v, ha, hv, h⟩ := hT.self_of_nhds u hu
  refine ⟨n, a, v, ha, hv, ?_⟩
  filter_upwards [hg, h] with s hs heq
  simp only [F, hs, ↓reduceDIte]
  exact heq

end Langlands.Endoscopy.GenericIntertwining.LeviParabolic
