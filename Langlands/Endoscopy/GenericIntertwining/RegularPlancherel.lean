import Langlands.Endoscopy.GenericIntertwining.BlockHolomorphicEntry

/-! # Specializing the meromorphic Plancherel comparison at regular values -/

noncomputable section
open Filter Topology

namespace Langlands.Endoscopy.GenericIntertwining.SameLeviFamily

universe u v w

/-- Both unnormalized operators for a pair of parabolics are holomorphic on flat
sections at `s₀`, and both scalar normalizers are analytic there. -/
def RegularReturnAt {G : Type u} [Group G] [TopologicalSpace G] [LocallyCompactSpace G]
    [NonarchimedeanGroup G] {M : Subgroup G} (K : Subgroup G)
    {V : Type v} [AddCommGroup V] [Module ℂ V]
    {Λ : Type w} [NormedAddCommGroup Λ] [NormedSpace ℂ Λ]
    (π : Λ → Representation ℂ M V) (J : ∀ s, SameLeviFamily M (π s))
    (r : Λ → LeviParabolic M → LeviParabolic M → ℂ) (P Q : LeviParabolic M) (s₀ : Λ) : Prop :=
  P.HolomorphicEntryAt Q K π (fun s => J s P Q) s₀ ∧
  Q.HolomorphicEntryAt P K π (fun s => J s Q P) s₀ ∧
  AnalyticAt ℂ (fun s => r s P Q) s₀ ∧ AnalyticAt ℂ (fun s => r s Q P) s₀

/-- The identity of meromorphic families gives equality on the entire induced
space at a regular parameter, even when one of the scalar factors vanishes. -/
theorem PlancherelOn.specialize {G : Type u} [Group G] [TopologicalSpace G] [LocallyCompactSpace G]
    [NonarchimedeanGroup G] {M K : Subgroup G}
    {V : Type v} [AddCommGroup V] [Module ℂ V]
    {Λ : Type w} [NormedAddCommGroup Λ] [NormedSpace ℂ Λ]
    {π : Λ → Representation ℂ M V} {J : ∀ s, SameLeviFamily M (π s)}
    {r : Λ → LeviParabolic M → LeviParabolic M → ℂ} {S : Set (LeviParabolic M)}
    {P Q : LeviParabolic M} {s₀ : Λ}
    (hp : PlancherelOn S π J r) (hP : P ∈ S) (hQ : Q ∈ S)
    (hK : ∀ g : G, ∃ p ∈ P.P, ∃ k ∈ K, g = p * k)
    (hf : P.HasFlatExtensions K π) (hr : RegularReturnAt K π J r P Q s₀)
    (f : P.toParabolic.sections (π s₀)) :
    J s₀ Q P (J s₀ P Q f) = (r s₀ Q P * r s₀ P Q) • f := by
  obtain ⟨O, _, hd, he⟩ := hp P hP Q hQ
  obtain ⟨h₁, h₂, ha, hb⟩ := hr
  obtain ⟨F, hF, rfl⟩ := hf s₀ f
  obtain ⟨n, a, H, hac, hH, hJ⟩ := h₁ F hF
  apply P.sections_ext_of_eval_eq hK
  intro k hk
  rw [← sub_eq_zero, ← Module.forall_dual_apply_eq_zero_iff ℂ]
  intro ℓ
  rw [map_sub, sub_eq_zero]
  have hleft : AnalyticAt ℂ
      (fun s => ℓ (P.toParabolic.eval (π s) (J s Q P (J s P Q (F s))) k)) s₀ := by
    have ht : AnalyticAt ℂ (fun s => ∑ i, a i s *
        ℓ (P.toParabolic.eval (π s) (J s Q P (H i s)) k)) s₀ :=
      Finset.analyticAt_fun_sum _ fun i _ => (hac i).mul (h₂.test (hH i) k hk ℓ)
    apply ht.congr
    filter_upwards [hJ] with s hs
    simp only [hs, map_sum, map_smul, Parabolic.eval_sum_smul, smul_eq_mul]
  have hright : AnalyticAt ℂ
      (fun s => ℓ (P.toParabolic.eval (π s) ((r s Q P * r s P Q) • F s) k)) s₀ := by
    have ht : AnalyticAt ℂ (fun s => r s Q P * r s P Q *
        ℓ (P.toParabolic.eval (π s₀) (F s₀) k)) s₀ := (hb.mul ha).mul analyticAt_const
    apply ht.congr
    filter_upwards with s
    change _ = ℓ ((r s Q P * r s P Q) • P.toParabolic.eval (π s) (F s) k)
    rw [map_smul, smul_eq_mul, hF s s₀ k hk]
  exact tendsto_nhds_unique_of_frequently_eq hleft.continuousAt hright.continuousAt
    ((mem_closure_iff_frequently.mp (hd s₀)).mono fun s hs => by rw [he s hs (F s)])

end Langlands.Endoscopy.GenericIntertwining.SameLeviFamily
