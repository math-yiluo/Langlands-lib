import Langlands.Stabilization.Local.Weighted.LeviRegroupingStatement
import Langlands.Stabilization.Local.Weighted.EndoscopicIndexProof

/-! # Regrouping by Levi spaces and then by images of parameters -/

open Filter Classical Langlands.Endoscopy.SimultaneousTransfer Langlands.Endoscopy.Weighted.OrbitalGerm

universe w x y

namespace Langlands.Stabilization.Local.Weighted

namespace LeviProjection

variable {L : Type w} [Fintype L] {T : Type x} [Fintype T] {U : L → Type y}
  [∀ l, Fintype (U l)] (D : LeviProjection L T U)
  {V : Type*} [AddCommGroup V] [Module ℂ V]

theorem sum_column (m : ℕ) (X : T → L → V)
    (hn : ∀ l u, D.leviElliptic l u → D.leviIndex l u ≠ 0) :
    ∑ t, D.column m X t = ∑ l, D.lower m l (D.fiber X l) := by
  simp only [column, Finset.smul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [← Finset.sum_fiberwise Finset.univ (D.project l), lower]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [fiber, Finset.smul_sum]
  refine Finset.sum_congr rfl fun t ht => ?_
  rw [(Finset.mem_filter.mp ht).2]
  by_cases he : D.leviElliptic l u
  · rw [ite_eq_left he, smul_smul, ← endoscopicIndexLaws.{0}.2.2.1 _ _ _ (hn l u he) _ _
      (fun _ => he)]
  · simp [he, endoscopicFactor]

omit [Fintype T] [∀ l, Fintype (U l)] in
theorem column_identity (e : T) (he : D.ambientElliptic e) (hi : D.ambientIndex e = 1)
    (hp : ∀ l, D.leviElliptic l (D.project l e)) (X : T → L → V) :
    D.column 1 X e = ∑ l, X e l := by
  simp [column, endoscopicFactor, he, hi, hp]

end LeviProjection

theorem leviRegroupingLaws : LeviRegroupingLaws := by
  intro L _ T _ U _ D m hn A B C F J h X Y P hf
  have hs : ∀ᶠ δ in F, ∑ t, D.column m (Y δ) t = P δ := by
    filter_upwards [hf] with δ hδ
    rw [D.sum_column m (Y δ) hn]
    simp only [P, properLeviTerms, LeviProjection.lower, LinearMap.sum_apply,
      LinearMap.comp_apply, LinearMap.smul_apply, map_sum, map_smul]
    refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun u _ => ?_
    by_cases he : D.leviElliptic l u
    · rw [hδ l u he]
    · simp [he, endoscopicFactor]
  refine ⟨hs, ?_⟩
  intro Z _ p O I R g hI
  constructor
  · intro hR
    refine ⟨hI.1, fun f => ?_⟩
    filter_upwards [hI.2 f, hR, hs] with δ h₁ h₂ h₃
    rw [h₁, h₂, h₃]
  intro e he hm hi hp hR S Q k hS hQ
  constructor
  · rintro _ ⟨δ, rfl⟩
    exact (supportedOn B p O).sub_mem (hI.1 (LinearMap.mem_range_self g δ))
      (hS.1 (LinearMap.mem_range_self k δ))
  · intro f
    filter_upwards [hI.2 f, hS.2 f, hR, hs, hQ] with δ h₁ h₂ h₃ h₄ h₅
    have hr : R δ = (∑ l, X e l) δ + Q δ := by
      rw [h₃, ← h₄, h₅, ← Finset.add_sum_erase _ _ (Finset.mem_univ e), hm,
        D.column_identity e he hi hp, LinearMap.sum_apply]
    simp only [LinearMap.sub_apply, h₁, h₂, hr, LinearMap.add_apply]
    abel

end Langlands.Stabilization.Local.Weighted
