import Langlands.Shimura.Satake.CartanOrbitEliminationStatement
import Mathlib.Order.Preorder.Finite

/-! # Elimination with a twisted coefficient relation -/

set_option autoImplicit false

namespace Langlands.Shimura.SatakeAlgebra

variable {Ω : Type*} [Field Ω] {Λ : Type*} [AddCommGroup Λ] {W : Type*}
variable {G : Type*} [Group G] {K B : Subgroup G} {ν : IwasawaValuation K B Λ}

/-- Subtraction of triangular elements cancels the maximal dominant coefficients. -/
theorem cartanOrbitElimination (C : CartanDatum ν)
    (act : W → Λ → Λ) (factor : W → Λ → Ωˣ) :
    CartanOrbitEliminationStatement C act factor := by
  classical
  intro hdom S R hlead P
  let _ : Preorder Λ :=
    { le := C.le
      le_refl := C.le_refl
      le_trans := C.le_trans }
  let down (μ : Λ) := (C.finite_le μ).toFinset
  let top (F : AddMonoidAlgebra Ω Λ) := F.coeff.support.filter (· ∈ C.D)
  let closure (F : AddMonoidAlgebra Ω Λ) := (top F).biUnion down
  have mem_top (F : AddMonoidAlgebra Ω Λ) (μ : Λ) :
      μ ∈ top F ↔ F.coeff μ ≠ 0 ∧ μ ∈ C.D := by
    simp only [top, Finset.mem_filter, Finsupp.mem_support_iff]
  have mem_closure (F : AddMonoidAlgebra Ω Λ) (l : Λ) :
      l ∈ closure F ↔ ∃ μ ∈ top F, l ∈ C.D ∧ C.le l μ := by
    simp only [closure, Finset.mem_biUnion, down, Set.Finite.mem_toFinset, Set.mem_ofPred_eq]
  suffices reduce : ∀ F : AddMonoidAlgebra Ω Λ, HasTwistedCoefficients act factor F →
      (∀ l, F.coeff l ≠ 0 → l ∈ S) → F ∈ R from reduce P
  intro F
  induction F using (measure fun F => (closure F).card).wf.induction with
  | h F ih =>
    intro hF hFS
    by_cases htop : (top F).Nonempty
    · obtain ⟨μ, hμ, hmax⟩ := Finset.exists_maximal htop
      obtain ⟨hFμ, hμD⟩ := (mem_top F μ).mp hμ
      obtain ⟨Q, hQR, hQ, hQμ, hQS⟩ := hlead μ hμD (hFS μ hFμ)
      let a : Ω := F.coeff μ / Q.coeff μ
      let F' := F - a • Q
      have hF' : HasTwistedCoefficients act factor F' := by
        intro s l
        simp only [F', AddMonoidAlgebra.coeff_sub, AddMonoidAlgebra.coeff_smul,
          Finsupp.sub_apply, Finsupp.smul_apply, smul_eq_mul, hF s l, hQ s l]
        ring
      have hF'μ : F'.coeff μ = 0 := by
        simp only [F', AddMonoidAlgebra.coeff_sub, AddMonoidAlgebra.coeff_smul,
          Finsupp.sub_apply, Finsupp.smul_apply, smul_eq_mul, a,
          div_mul_cancel₀ _ hQμ, sub_self]
      have hsupp l (hl : F'.coeff l ≠ 0) : F.coeff l ≠ 0 ∨ Q.coeff l ≠ 0 := by
        by_contra! h
        exact hl (by simp [F', h.1, h.2])
      have hsmall : closure F' ⊂ closure F := by
        rw [Finset.ssubset_iff_of_subset]
        · refine ⟨μ, (mem_closure F μ).mpr ⟨μ, hμ, hμD, C.le_refl μ⟩, ?_⟩
          intro h
          obtain ⟨l, hl, _, hμl⟩ := (mem_closure F' μ).mp h
          obtain ⟨hF'l, hlD⟩ := (mem_top F' l).mp hl
          have heq : l = μ := by
            rcases hsupp l hF'l with hFl | hQl
            · exact C.le_antisymm _ _ (hmax ((mem_top F l).mpr ⟨hFl, hlD⟩) hμl) hμl
            · exact C.le_antisymm _ _ (hQS l hQl).2 hμl
          exact hF'l (by simpa only [heq] using hF'μ)
        · intro l hl
          obtain ⟨η, hη, hlD, hlη⟩ := (mem_closure F' l).mp hl
          obtain ⟨hF'η, hηD⟩ := (mem_top F' η).mp hη
          rcases hsupp η hF'η with hFη | hQη
          · exact (mem_closure F l).mpr ⟨η, (mem_top F η).mpr ⟨hFη, hηD⟩, hlD, hlη⟩
          · exact (mem_closure F l).mpr ⟨μ, hμ, hlD, C.le_trans _ _ _ hlη (hQS η hQη).2⟩
      have hF'R : F' ∈ R := ih F' (Finset.card_lt_card hsmall) hF' fun l hl =>
        (hsupp l hl).elim (hFS l) (fun hQl => (hQS l hQl).1)
      simpa only [F', sub_add_cancel] using R.add_mem hF'R (R.smul_mem a hQR)
    · have hzero : F = 0 := by
        apply AddMonoidAlgebra.coeff_injective
        ext l
        obtain ⟨s, hs⟩ := hdom l
        by_contra hne
        have hne' : F.coeff l ≠ 0 := by simpa using hne
        exact htop ⟨act s l, (mem_top F _).mpr
          ⟨by rw [hF s l]; exact mul_ne_zero (Units.ne_zero _) hne', hs⟩⟩
      rw [hzero]
      exact R.zero_mem

end Langlands.Shimura.SatakeAlgebra
