import Langlands.BaseChange.AuxiliaryHenselOrder
import Langlands.BaseChange.AuxiliaryGroupTest

/-!
# Choice of the level of the auxiliary test

The construction of the inducing character of the auxiliary test of Henniart–Herb,
*Automorphic induction for GL(n)*, Appendix A.1 (printed pp. 185–186), uses a level `a ≥ 1` at
which no nontrivial root of unity of a given order `M` is congruent to `1` modulo `ϖ^a`. Such a
level exists because there are finitely many `M`-th roots of unity and `⋂_a ϖ^a O = 0`.
-/

noncomputable section

open ValuativeRel Langlands.BushnellKutzko

namespace Langlands.BaseChange.ResidueRigidity

universe u

variable {K : Type u} [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K] {N : ℕ}

/-- A scalar lying in every principal congruence subgroup is `1`. -/
theorem eq_one_of_forall_scalar_mem (hN : 0 < N) {ϖ : 𝒪[K]} (hϖ : Irreducible ϖ) {z : Kˣ}
    (h : ∀ a, Matrix.GeneralLinearGroup.scalar (Fin N) z ∈
      principalCongruence (n := Fin N) hϖ a) : z = 1 := by
  set i : Fin N := ⟨0, hN⟩
  have hdiag : ∀ a, ∃ t : 𝒪[K], (t : K) = (z : K) - 1 ∧ ∃ c, t = ϖ ^ a * c := by
    intro a
    obtain ⟨g, hg, hgz⟩ := Subgroup.mem_map.1 (h a)
    obtain ⟨B, hB⟩ := exists_sub_one_eq_smul_of_mem_ker a hg
    refine ⟨(g : Matrix (Fin N) (Fin N) 𝒪[K]) i i - 1, ?_, B i i, ?_⟩
    · have h1 := congrArg (fun x : Matrix.GeneralLinearGroup (Fin N) K =>
        (x : Matrix (Fin N) (Fin N) K) i i) hgz
      have h2 : ((g : Matrix (Fin N) (Fin N) 𝒪[K]) i i : K) = (z : K) := by
        simpa [Matrix.GeneralLinearGroup.scalar, Matrix.scalar_apply,
          Matrix.GeneralLinearGroup.map_apply] using h1
      push_cast
      rw [h2]
    · have := congrFun (congrFun hB i) i
      simpa using this
  have hO : IsHausdorff (Ideal.span {ϖ}) 𝒪[K] :=
    (isAdicComplete_span_uniformizer hϖ).toIsHausdorff
  obtain ⟨t, ht, -⟩ := hdiag 0
  have ht0 : t = 0 := IsHausdorff.haus' (I := Ideal.span {ϖ}) t fun a => by
    obtain ⟨t', ht', c, hc⟩ := hdiag a
    have htt : t = t' := Subtype.ext (ht.trans ht'.symm)
    rw [smodEq_span_pow_iff]
    exact ⟨c, by rw [sub_zero, htt, hc]⟩
  apply Units.ext
  have h1 : (z : K) - 1 = 0 := by
    rw [← ht, ht0]
    rfl
  rw [Units.val_one]
  exact sub_eq_zero.1 h1

/-- **Choice of the level.** For `M > 0` there is `a ≥ 1` such that no `M`-th root of unity
other than `1` has its scalar matrix in the principal congruence subgroup of level `a`. -/
theorem exists_level_rootsOfUnity (hN : 0 < N) {ϖ : 𝒪[K]} (hϖ : Irreducible ϖ) {M : ℕ}
    (hM : 0 < M) :
    ∃ a, 1 ≤ a ∧ ∀ z : Kˣ, z ^ M = 1 →
      Matrix.GeneralLinearGroup.scalar (Fin N) z ∈ principalCongruence (n := Fin N) hϖ a →
        z = 1 := by
  classical
  have hfin : {z : Kˣ | z ^ M = 1}.Finite := by
    refine Set.Finite.subset ((Polynomial.nthRoots M (1 : K)).toFinset.finite_toSet.preimage
      (Set.injOn_of_injective Units.val_injective)) ?_
    intro z hz
    simp only [Set.mem_preimage, Finset.mem_coe, Multiset.mem_toFinset,
      Polynomial.mem_nthRoots hM]
    rw [← Units.val_pow_eq_pow_val, hz, Units.val_one]
  have hex : ∀ z : Kˣ, z ≠ 1 → ∃ a,
      Matrix.GeneralLinearGroup.scalar (Fin N) z ∉ principalCongruence (n := Fin N) hϖ a := by
    intro z hz
    by_contra hcon
    push Not at hcon
    exact hz (eq_one_of_forall_scalar_mem hN hϖ hcon)
  choose! A hA using hex
  refine ⟨1 + hfin.toFinset.sup A, by omega, fun z hz hmem => ?_⟩
  by_contra hz1
  apply hA z hz1
  have hle : A z ≤ 1 + hfin.toFinset.sup A :=
    (Finset.le_sup (hfin.mem_toFinset.2 hz)).trans (by omega)
  exact principalCongruence_antitone hϖ hle hmem

end Langlands.BaseChange.ResidueRigidity
