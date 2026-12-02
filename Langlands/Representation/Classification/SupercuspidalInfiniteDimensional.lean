import Langlands.Representation.CuspidalSupport.LeviSplitContraction
import Langlands.Representation.Classification.Supercuspidal

/-!
# Supercuspidal representations of `GL_n`, `n ≥ 2`, are infinite dimensional

A finite-dimensional smooth representation of a topological group is trivial on an open
subgroup. For `GL_n(F)` over a nonarchimedean local field `F` with `n ≥ 2`, conjugation by
diagonal torus elements moves every element of the unipotent radical of the two-block parabolic
of shape `(1, n - 1)` into any neighbourhood of the identity, so a finite-dimensional smooth
representation is trivial on that unipotent radical and its Jacquet module along it is the whole
space. A supercuspidal representation on a nonzero space is therefore infinite dimensional. See
the paired Markdown.
-/

noncomputable section

open Filter Topology

namespace Langlands

/-- A finite-dimensional smooth representation of a topological group is trivial on an open
subgroup. -/
theorem exists_openSubgroup_trivial_of_finiteDimensional {G : Type*} [Group G]
    [TopologicalSpace G] {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (ρ : Representation ℂ G V) (hρ : IsSmooth ρ) :
    ∃ K : OpenSubgroup G, ∀ k ∈ K, ρ k = 1 := by
  classical
  let b := Module.finBasis ℂ V
  choose K hK using fun i => hρ (b i)
  refine ⟨Finset.univ.inf K, fun k hk => b.ext fun i => ?_⟩
  have hk' : k ∈ K i := (Finset.inf_le (Finset.mem_univ i) : Finset.univ.inf K ≤ K i) hk
  exact (Representation.mem_invariants _ _).mp (hK i) ⟨k, hk'⟩

namespace GeneralLinear

variable {F : Type*} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {n : ℕ}

/-- **Supercuspidal representations of `GL_n`, `n ≥ 2`, are infinite dimensional.** -/
theorem not_finiteDimensional_of_isSupercuspidal (hn : 2 ≤ n) {V : Type*} [AddCommGroup V]
    [Module ℂ V] [Nontrivial V] (π : Representation ℂ (GeneralLinear n F) V)
    (hπ : IsSupercuspidal π) : ¬ FiniteDimensional ℂ V := by
  intro hfin
  obtain ⟨K, hK⟩ := exists_openSubgroup_trivial_of_finiteDimensional π hπ.1.1
  obtain ⟨ϖ, hϖ⟩ := Iwasawa.exists_isUniformizingElement F
  have ha : 0 + 1 < n := by omega
  let B := CuspidalSupport.LeviAdmissibility.twoBlock n 0 ha
  -- the unipotent radical of the two-block parabolic acts trivially
  have hN : ∀ g ∈ B.unipotentSubgroup F, π g = 1 := by
    intro g hg
    have hu := CuspidalSupport.LeviAdmissibility.splitUnipotent_of_mem_twoBlock ha hg
    have hu' := CuspidalSupport.LeviAdmissibility.splitUnipotent_of_mem_twoBlock ha
      ((B.unipotentSubgroup F).inv_mem hg)
    obtain ⟨N, hNt⟩ := CuspidalSupport.LeviAdmissibility.torus_conj_eventually_mem ha hϖ hu hu'
      (K.mem_nhds_one)
    let lam : Fin n → ℤ := fun p => if p.val = 0 then max N 0 else 0
    have hanti : Antitone lam := by
      intro p q hpq
      simp only [lam]
      split_ifs with h₁ h₂ <;> omega
    have hgap : N ≤ lam ⟨0, by omega⟩ - lam ⟨0 + 1, ha⟩ := by
      simp only [lam]
      simp
    have hmem := hNt lam hanti hgap
    set t := Iwasawa.torus ϖ lam
    have h1 : π (t * g * t⁻¹) = 1 := hK _ hmem
    calc π g = π (t⁻¹ * (t * g * t⁻¹) * t) := by congr 1; group
      _ = π t⁻¹ * π (t * g * t⁻¹) * π t := by rw [map_mul, map_mul]
      _ = 1 := by rw [h1, mul_one, ← map_mul, inv_mul_cancel, map_one]
  -- the two-block parabolic is proper
  have hB : B.parabolic F ≠ ⊤ := by
    intro htop
    have hs := CuspidalSupport.block_indices_subsingleton_of_parabolic_eq_top _ htop
    have h01 : (⟨0, by simp [B, CuspidalSupport.LeviAdmissibility.twoBlock]⟩ :
        Fin B.length) = ⟨1, by simp [B, CuspidalSupport.LeviAdmissibility.twoBlock]⟩ :=
      Subsingleton.elim _ _
    exact absurd (congrArg Fin.val h01) (by simp)
  have hsub := hπ.2 B hB 1
  -- the Jacquet module along the unipotent radical is the whole space
  have htriv : ∀ x ∈ B.conjugateUnipotent 1, π x = 1 := by
    intro x hx
    obtain ⟨g, hg, rfl⟩ := Subgroup.mem_map.mp hx
    change π ((MulAut.conj (1 : GeneralLinear n F)) g) = 1
    rw [map_one, MulAut.one_apply]
    exact hN g hg
  have hker : Representation.Coinvariants.ker (π.comp (B.conjugateUnipotent 1).subtype) = ⊥ := by
    rw [Representation.Coinvariants.ker, Submodule.span_eq_bot]
    rintro _ ⟨⟨g, w⟩, rfl⟩
    change π g.1 w - w = 0
    rw [htriv g.1 g.2, Module.End.one_apply, sub_self]
  obtain ⟨v, hv⟩ := exists_ne (0 : V)
  apply hv
  have h0 : Representation.Coinvariants.mk (π.comp (B.conjugateUnipotent 1).subtype) v = 0 :=
    Subsingleton.elim _ _
  rw [Representation.Coinvariants.mk_eq_zero, hker] at h0
  exact (Submodule.mem_bot ℂ).mp h0

end GeneralLinear

end Langlands
