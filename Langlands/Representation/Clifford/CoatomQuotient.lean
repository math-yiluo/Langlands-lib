import Langlands.Representation.Category.FiniteIndexRestriction
import Langlands.Representation.Classification.Cosocle

/-!
# Irreducible quotients through a group acting by the same operators

Two representations of possibly different groups on the same space that act by the same set of
operators have the same subrepresentations. The quotient of a representation by a maximal proper
subrepresentation is irreducible. Consequently, a representation whose operators are those of the
restriction of an irreducible representation to a normal subgroup of finite index has an
irreducible quotient.
-/

noncomputable section

namespace Langlands.Clifford

open Representation

universe uG uΓ uV

variable {G : Type uG} [Group G] {Γ : Type uΓ} [Group Γ]
variable {V : Type uV} [AddCommGroup V] [Module ℂ V]

/-- Two representations on the same space acting by the same set of operators have the same
subrepresentations. -/
def subrepresentationOrderIso (ρ : Representation ℂ G V) (ρ' : Representation ℂ Γ V)
    (h₁ : ∀ g, ∃ γ, ρ g = ρ' γ) (h₂ : ∀ γ, ∃ g, ρ' γ = ρ g) :
    Subrepresentation ρ ≃o Subrepresentation ρ' where
  toFun S := ⟨S.toSubmodule, fun γ v hv => by
    obtain ⟨g, hg⟩ := h₂ γ
    rw [hg]
    exact S.apply_mem_toSubmodule g hv⟩
  invFun S := ⟨S.toSubmodule, fun g v hv => by
    obtain ⟨γ, hγ⟩ := h₁ g
    rw [hγ]
    exact S.apply_mem_toSubmodule γ hv⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_rel_iff' := Iff.rfl

/-- The quotient map onto the quotient representation by a subrepresentation. -/
def quotientIntertwining {ρ : Representation ℂ G V} (M : Subrepresentation ρ) :
    IntertwiningMap ρ M.quotient where
  toLinearMap := M.toSubmodule.mkQ
  isIntertwining' _ := LinearMap.ext fun _ => rfl

theorem quotientIntertwining_apply {ρ : Representation ℂ G V} (M : Subrepresentation ρ) (v : V) :
    quotientIntertwining M v = Submodule.Quotient.mk v :=
  rfl

theorem quotientIntertwining_surjective {ρ : Representation ℂ G V} (M : Subrepresentation ρ) :
    Function.Surjective (quotientIntertwining M) :=
  Submodule.mkQ_surjective M.toSubmodule

theorem ker_quotientIntertwining {ρ : Representation ℂ G V} (M : Subrepresentation ρ) :
    (quotientIntertwining M).ker = M :=
  Subrepresentation.ext (Submodule.ker_mkQ M.toSubmodule)

/-- The quotient by a maximal proper subrepresentation is irreducible. -/
theorem isIrreducible_quotient_of_isCoatom {ρ : Representation ℂ G V} (M : Subrepresentation ρ)
    (hM : IsCoatom M) : M.quotient.IsIrreducible :=
  (Classification.isIrreducible_iff_isCoatom_ker (quotientIntertwining M)
    (quotientIntertwining_surjective M)).mpr ((ker_quotientIntertwining M).symm ▸ hM)

/-- If every operator of `ρ` is an operator of the restriction of an irreducible representation
`R` of `Γ` to a normal subgroup `Γ₀` of finite index, and conversely, then `ρ` has a maximal proper
subrepresentation. -/
theorem exists_isCoatom_of_finiteIndex (Γ₀ : Subgroup Γ) [Γ₀.Normal] [Γ₀.FiniteIndex]
    (R : Representation ℂ Γ V) (hR : R.IsIrreducible) (ρ : Representation ℂ G V)
    (h₁ : ∀ g, ∃ γ : Γ₀, ρ g = R γ) (h₂ : ∀ γ : Γ₀, ∃ g, R γ = ρ g) :
    ∃ M : Subrepresentation ρ, IsCoatom M := by
  obtain ⟨M, hM⟩ := FiniteIndexRestriction.exists_isCoatom R Γ₀ hR
  let e := subrepresentationOrderIso ρ (R.comp Γ₀.subtype) h₁ h₂
  exact ⟨e.symm M, (e.symm.isCoatom_iff M).mpr hM⟩

/-- An operator commuting with an irreducible representation is the scalar `a` when some linear
map that is nonzero somewhere turns it into multiplication by `a`: the range of the operator
minus `a` is a subrepresentation killed by that map, hence zero. -/
theorem eq_smul_of_commute_of_isIrreducible {W : Type*} [AddCommGroup W] [Module ℂ W]
    (R : Representation ℂ Γ V) (hR : R.IsIrreducible) (t : V →ₗ[ℂ] V) (a : ℂ)
    (ht : ∀ γ, R γ ∘ₗ t = t ∘ₗ R γ) (f : V →ₗ[ℂ] W) (hf : ∀ u, f (t u) = a • f u) (x : V)
    (hx : f x ≠ 0) (u : V) : t u = a • u := by
  obtain ⟨L, hL⟩ : ∃ L : V →ₗ[ℂ] V, L = t - a • LinearMap.id := ⟨_, rfl⟩
  have hLu : ∀ u, L u = t u - a • u := fun u => by
    rw [hL, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply]
  have hRL : ∀ γ u, R γ (L u) = L (R γ u) := fun γ u => by
    rw [hLu, hLu, map_sub, map_smul, ← LinearMap.comp_apply, ht γ, LinearMap.comp_apply]
  let S : Subrepresentation R := ⟨LinearMap.range L, fun γ _ hv => by
    obtain ⟨u, rfl⟩ := hv
    exact ⟨R γ u, (hRL γ u).symm⟩⟩
  have hfL : ∀ u, f (L u) = 0 := fun u => by
    rw [hLu, map_sub, map_smul, hf, sub_self]
  rcases hR.eq_bot_or_eq_top S with hS | hS
  · have hmem : L u ∈ S := LinearMap.mem_range_self L u
    rw [hS] at hmem
    have h0 : L u = 0 := (Submodule.mem_bot ℂ).mp hmem
    rwa [hLu, sub_eq_zero] at h0
  · have hmem : x ∈ S := by
      rw [hS]
      exact Submodule.mem_top
    obtain ⟨u, hu⟩ := hmem
    exact absurd (hu ▸ hfL u) hx

end Langlands.Clifford
