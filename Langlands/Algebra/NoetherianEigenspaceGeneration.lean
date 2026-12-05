import Langlands.Algebra.CommutingDimensionHelpers
import Langlands.Algebra.EulerEndomorphismCoinvariants
import Mathlib.RingTheory.Noetherian.Basic

/-! # Generation of an eigenspace by operators of weight zero -/

set_option autoImplicit false

namespace Langlands.Algebra

variable {k V A J : Type*} [Field k] [AddCommGroup V] [Module k V] [Ring A] [Algebra k A]

local notation "E" => Module.End k V

/-- An algebra of operators commuting with `D` acts on each eigenspace of `D`. -/
def restrictEigenspaceAlgHom (D : E) (χ : k) (B : Subalgebra k E)
    (hB : ∀ F : B, Commute D (F : E)) : B →ₐ[k] Module.End k (D.eigenspace χ) :=
  Langlands.CommutingDimension.restrictionAlgHom k V B (D.eigenspace χ) fun F v hv => by
    rw [Module.End.mem_eigenspace_iff] at hv ⊢
    change (D * (F : E)) v = _
    rw [(hB F).eq, Module.End.mul_apply, hv, map_smul]

theorem endomorphismCommutator_eigenvector (D F : E) {χ w : k} (v : V)
    (hv : v ∈ D.eigenspace χ) (hF : endomorphismCommutator D F = w • F) :
    F v ∈ D.eigenspace (χ + w) := by
  have h := DFunLike.congr_fun hF v
  change D (F v) - F (D v) = w • F v at h
  rw [Module.End.mem_eigenspace_iff] at hv ⊢
  rw [hv, map_smul] at h
  rw [add_smul, add_comm, ← sub_eq_iff_eq_add]
  exact h

/-- If an algebra has a spanning family of operators of known commutator weights on a
Noetherian module, an eigenspace is finite over any invariant operator algebra that
contains the weight-zero members of that family. -/
theorem moduleFinite_eigenspace_of_weight_spanning (ψ : A →ₐ[k] E)
    (D : E) (χ : k) (u : J → A) (w : J → k)
    (hspan : Submodule.span k (Set.range u) = ⊤)
    (hwt : ∀ j, endomorphismCommutator D (ψ (u j)) = w j • ψ (u j))
    (B : Subalgebra k E) (hB : ∀ F : B, Commute D (F : E))
    (hzero : ∀ j, w j = 0 → ψ (u j) ∈ B)
    (hNoeth : letI := Module.compHom V ψ.toRingHom
      IsNoetherian A V) :
    Module.Finite (restrictEigenspaceAlgHom D χ B hB).range (D.eigenspace χ) := by
  classical
  let _ := Module.compHom V ψ.toRingHom
  let M := D.eigenspace χ
  let q := restrictEigenspaceAlgHom D χ B hB
  let C := q.range
  have hfg : (Submodule.span A (M : Set V)).FG := isNoetherian_def.mp hNoeth _
  obtain ⟨f, hf, he⟩ := (Submodule.fg_span_iff_fg_span_finset_subset (M : Set V)).mp hfg
  let g (v : (f : Set V)) : M := ⟨v, hf v.2⟩
  let S := Submodule.span C (Set.range g)
  let W := (S.restrictScalars k).map M.subtype
  let N := ⨆ μ : k, ⨆ (_ : μ ≠ χ), D.eigenspace μ
  have hdis : Disjoint M N :=
    D.eigenspaces_iSupIndep.disjoint_biSup (y := {μ : k | μ ≠ χ}) (by simp)
  have hWM : W ≤ M := by
    rintro _ ⟨v, _, rfl⟩
    exact v.2
  have hgen (j : J) (v : V) (hv : v ∈ (f : Set V)) : ψ (u j) v ∈ W ⊔ N := by
    by_cases hw : w j = 0
    · apply (le_sup_left : W ≤ W ⊔ N)
      let a : B := ⟨ψ (u j), hzero j hw⟩
      let c : C := ⟨q a, ⟨a, rfl⟩⟩
      have hvS : g ⟨v, hv⟩ ∈ S := Submodule.subset_span (Set.mem_range_self _)
      exact ⟨c • g ⟨v, hv⟩, S.smul_mem c hvS, rfl⟩
    · apply (le_sup_right : N ≤ W ⊔ N)
      apply Submodule.mem_iSup_of_mem (χ + w j)
      apply Submodule.mem_iSup_of_mem (show χ + w j ≠ χ by simpa using hw)
      exact endomorphismCommutator_eigenvector D _ v (hf hv) (hwt j)
  have hact (a : A) (v : V) (hv : v ∈ (f : Set V)) : ψ a v ∈ W ⊔ N := by
    have hle : Submodule.span k (Set.range u) ≤
        (W ⊔ N).comap ((LinearMap.applyₗ (R := k) v).comp ψ.toLinearMap) := by
      rw [Submodule.span_le]
      rintro _ ⟨j, rfl⟩
      exact hgen j v hv
    exact hle (hspan.symm ▸ (Submodule.mem_top : a ∈ (⊤ : Submodule k A)))
  have hMle : M ≤ W ⊔ N := by
    intro v hv
    have ht : v ∈ Submodule.span A (f : Set V) := he ▸ Submodule.subset_span hv
    clear hv
    have hi (a : A) : ψ a v ∈ W ⊔ N := by
      induction ht using Submodule.span_induction generalizing a with
      | mem v hv => exact hact a v hv
      | zero => simp
      | add x y hx hy ihx ihy => rw [map_add]; exact (W ⊔ N).add_mem (ihx a) (ihy a)
      | smul b x hx ih =>
        change ψ a (ψ b x) ∈ W ⊔ N
        rw [← Module.End.mul_apply, ← map_mul]
        exact ih (a * b)
    simpa using hi 1
  have hW : M ≤ W := by
    intro v hv
    obtain ⟨x, hx, y, hy, rfl⟩ := Submodule.mem_sup.mp (hMle hv)
    have hy' : y ∈ M := by
      rw [← add_sub_cancel_left x y]
      exact M.sub_mem hv (hWM hx)
    have hy0 := (Submodule.mem_bot k).mp (hdis.le_bot ⟨hy', hy⟩)
    simpa [hy0] using hx
  have hS : S = ⊤ := Submodule.eq_top_iff'.mpr fun v => by
    obtain ⟨v', hv', he⟩ := hW v.2
    exact (Subtype.ext he : v' = v) ▸ hv'
  exact Module.Finite.of_fg_top (hS ▸ Submodule.fg_span (Set.finite_range g))

end Langlands.Algebra
