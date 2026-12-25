import Langlands.Stabilization.Local.Weighted.RhoProjectionStatement

/-! # Proof of the regrouping laws for projected root coefficients -/

noncomputable section
open Classical Langlands.GMFamily

universe u

namespace Langlands.Stabilization.Local.Weighted

section Projection

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

private theorem restrictedRoot_finsetSum (a : Submodule ℝ E) {ι : Type*} (s : Finset ι)
    (f : ι → E) : restrictedRoot a (∑ i ∈ s, f i) = ∑ i ∈ s, restrictedRoot a (f i) :=
  map_sum a.orthogonalProjectionOnto f s

private theorem restrictedRoot_realSmul (a : Submodule ℝ E) (t : ℝ) (x : E) :
    restrictedRoot a (t • x) = t • restrictedRoot a x :=
  map_smul a.orthogonalProjectionOnto t x

private theorem restrictedRoot_natSmul (a : Submodule ℝ E) (n : ℕ) (x : E) :
    restrictedRoot a (n • x) = n • restrictedRoot a x :=
  map_nsmul a.orthogonalProjectionOnto n x

private theorem restrictedRoot_zeroVec (a : Submodule ℝ E) : restrictedRoot a (0 : E) = 0 :=
  map_zero a.orthogonalProjectionOnto

/-- Projecting to `a` and then to `b ≤ a` is projecting to `b`. -/
private theorem restrictedRoot_of_le {a b : Submodule ℝ E} (h : b ≤ a) (x : E) :
    restrictedRoot b (restrictedRoot a x : E) = restrictedRoot b x := by
  unfold restrictedRoot
  rw [← Submodule.starProjection_apply]
  exact Submodule.orthogonalProjectionOnto_starProjection_of_le h x

end Projection

private theorem mem_positiveMultiples_iff {F : Type*} [NormedAddCommGroup F] {R : Finset F}
    {β γ : F} : γ ∈ positiveMultiples R β ↔ γ ∈ R ∧ ∃ n : ℕ, 0 < n ∧ γ = n • β :=
  Finset.mem_filter

/-- `RhoProjectionLaws`: the projected coefficient sums stay on the root lines, are
transitive along nested subspaces at nonzero roots, and their sums over positive
multiples agree with those of the projected leading vectors. -/
theorem rhoProjectionLaws : RhoProjectionLaws.{u} := by
  intro E _ _ _ a roots indiv T I ρ c hR hT hproj
  dsimp only
  refine ⟨?_, ?_, ?_⟩
  · -- the coefficient sums stay on the root lines
    intro hρ α
    have hmem : projectedRho a roots ρ α ∈ (ℝ ∙ α) := by
      refine Submodule.sum_mem _ fun β hβ => ?_
      rw [Finset.mem_filter] at hβ
      obtain ⟨t, ht⟩ := hρ β hβ.1
      rw [ht, restrictedRoot_realSmul, hβ.2]
      exact Submodule.smul_mem _ t (Submodule.mem_span_singleton_self α)
    obtain ⟨t, ht⟩ := Submodule.mem_span_singleton.1 hmem
    exact ⟨t, ht.symm⟩
  · -- transitivity along `b ≤ a`
    intro b hba α hα
    have hcomp : ∀ δ : a, restrictedRoot b (projectedRho a roots ρ δ : E) =
        ∑ β ∈ roots with restrictedRoot a β = δ, restrictedRoot b (ρ β) := by
      intro δ
      rw [projectedRho, Submodule.coe_sum, restrictedRoot_finsetSum]
      exact Finset.sum_congr rfl fun β _ => restrictedRoot_of_le hba (ρ β)
    simp_rw [hcomp]
    rw [Finset.sum_fiberwise_eq_sum_filter, projectedRho]
    refine Finset.sum_congr ?_ fun _ _ => rfl
    ext β
    simp only [Finset.mem_filter]
    constructor
    · rintro ⟨hβ, hb⟩
      have hb' : restrictedRoot b (restrictedRoot a β : E) = α := by
        rw [restrictedRoot_of_le hba]; exact hb
      refine ⟨hβ, hproj β hβ ?_, hb'⟩
      intro h0
      rw [h0, Submodule.coe_zero, restrictedRoot_zeroVec] at hb'
      exact hα hb'.symm
    · rintro ⟨hβ, -, hb⟩
      exact ⟨hβ, by rwa [restrictedRoot_of_le hba] at hb⟩
  · -- sums over positive multiples
    intro hc α hα
    have hα0 : α ≠ 0 := fun h => hT.1 (h ▸ hT.2.1 hα)
    rw [Finset.sum_sub_distrib, sub_eq_zero]
    simp only [projectedRho]
    rw [Finset.sum_fiberwise_eq_sum_filter, Finset.sum_fiberwise_eq_sum_filter]
    have hc' : ∀ β ∈ indiv.filter (fun β => restrictedRoot a β ∈ positiveMultiples T α),
        restrictedRoot a (c β) = ∑ γ ∈ positiveMultiples roots β, restrictedRoot a (ρ γ) := by
      intro β hβ
      rw [← hc β (Finset.mem_filter.1 hβ).1, restrictedRoot_finsetSum]
    rw [Finset.sum_congr rfl hc', ← Finset.sum_biUnion]
    · refine Finset.sum_congr ?_ fun _ _ => rfl
      ext γ
      rw [Finset.mem_filter, Finset.mem_biUnion]
      constructor
      · rintro ⟨hγ, hPγ⟩
        obtain ⟨hγT, -⟩ := mem_positiveMultiples_iff.1 hPγ
        obtain ⟨β, ⟨hβI, hγβ⟩, -⟩ := hR.2.2 γ hγ
        obtain ⟨-, n, hn, hγn⟩ := mem_positiveMultiples_iff.1 hγβ
        have hpγ : restrictedRoot a γ = n • restrictedRoot a β := by
          rw [hγn, restrictedRoot_natSmul]
        have hβ0 : restrictedRoot a β ≠ 0 := by
          intro h0
          rw [hpγ, h0, smul_zero] at hγT
          exact hT.1 hγT
        have hβT : restrictedRoot a β ∈ T := hproj β (hR.2.1 hβI) hβ0
        obtain ⟨α', ⟨hα'I, hβα'⟩, -⟩ := hT.2.2 _ hβT
        obtain ⟨-, k, hk, hβk⟩ := mem_positiveMultiples_iff.1 hβα'
        have hα' : α' = α := by
          refine (hT.2.2 _ hγT).unique ⟨hα'I, ?_⟩ ⟨hα, hPγ⟩
          refine mem_positiveMultiples_iff.2 ⟨hγT, n * k, Nat.mul_pos hn hk, ?_⟩
          rw [hpγ, hβk, smul_smul]
        subst hα'
        exact ⟨β, Finset.mem_filter.2 ⟨hβI, hβα'⟩, hγβ⟩
      · rintro ⟨β, hβS, hγβ⟩
        obtain ⟨hβI, hβP⟩ := Finset.mem_filter.1 hβS
        obtain ⟨-, m, hm, hβm⟩ := mem_positiveMultiples_iff.1 hβP
        obtain ⟨hγ, n, hn, hγn⟩ := mem_positiveMultiples_iff.1 hγβ
        have hpγ : restrictedRoot a γ = (n * m) • α := by
          rw [hγn, restrictedRoot_natSmul, hβm, smul_smul]
        have hne : restrictedRoot a γ ≠ 0 := by
          rw [hpγ, ← Nat.cast_smul_eq_nsmul ℝ]
          intro h
          rcases smul_eq_zero.1 h with h | h
          · exact (Nat.mul_pos hn hm).ne' (by exact_mod_cast h)
          · exact hα0 h
        exact ⟨hγ, mem_positiveMultiples_iff.2
          ⟨hproj γ hγ hne, n * m, Nat.mul_pos hn hm, hpγ⟩⟩
    · intro β₁ hβ₁ β₂ hβ₂ hne
      rw [Function.onFun, Finset.disjoint_left]
      intro γ h₁ h₂
      apply hne
      have hγ : γ ∈ roots := (mem_positiveMultiples_iff.1 h₁).1
      exact (hR.2.2 γ hγ).unique ⟨(Finset.mem_filter.1 (Finset.mem_coe.1 hβ₁)).1, h₁⟩
        ⟨(Finset.mem_filter.1 (Finset.mem_coe.1 hβ₂)).1, h₂⟩

end Langlands.Stabilization.Local.Weighted
