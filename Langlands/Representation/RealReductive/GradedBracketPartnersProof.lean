import Langlands.Representation.RealReductive.GradedBracketPartnersStatement
import Mathlib.LinearAlgebra.Eigenspace.Minpoly
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.Data.Fin.Tuple.Sort

/-! # Lifting coordinates through the bracket pairing -/

noncomputable section
set_option autoImplicit false

namespace Langlands.RealReductive

open Module

universe u

namespace GradedPair

variable {L : Type u} [LieRing L] [LieAlgebra ℝ L] [FiniteDimensional ℝ L]

private theorem lift_coord (f : L →ₗ[ℝ] ℝ) (E F : Submodule ℝ L)
    (h : ∀ X ∈ E, X ≠ 0 → ∃ Y ∈ F, f ⁅X, Y⁆ ≠ 0) (a : Dual ℝ E) :
    ∃ Y : F, ∀ X : E, f ⁅X.val, Y.val⁆ = a X := by
  let B : E →ₗ[ℝ] Dual ℝ F :=
    { toFun := fun X =>
        { toFun := fun Y => f ⁅X.val, Y.val⁆
          map_add' := fun _ _ => by simp only [Submodule.coe_add, lie_add, map_add]
          map_smul' := fun _ _ => by simp only [Submodule.coe_smul_of_tower, lie_smul,
            map_smul, RingHom.id_apply] }
      map_add' := fun _ _ => LinearMap.ext fun _ => by
        simp only [LinearMap.coe_mk, AddHom.coe_mk, Submodule.coe_add, add_lie, map_add,
          LinearMap.add_apply]
      map_smul' := fun _ _ => LinearMap.ext fun _ => by
        simp only [LinearMap.coe_mk, AddHom.coe_mk, Submodule.coe_smul_of_tower, smul_lie,
          map_smul, LinearMap.smul_apply, RingHom.id_apply] }
  have hinj : Function.Injective B := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro X hX
    apply Subtype.ext
    by_contra hn
    obtain ⟨Y, hY, hne⟩ := h X X.prop hn
    exact hne (DFunLike.congr_fun hX ⟨Y, hY⟩)
  obtain ⟨b, hb⟩ := LinearMap.dualMap_surjective_of_injective hinj a
  refine ⟨(evalEquiv ℝ F).symm b, fun X => ?_⟩
  change B X ((evalEquiv ℝ F).symm b) = a X
  rw [apply_evalEquiv_symm_apply]
  exact DFunLike.congr_fun hb X

end GradedPair

theorem gradedBracketPartners : GradedBracketPartners.{u} := by
  classical
  intro L _ _ _ D f h
  let T : End ℝ L :=
    { toFun := fun X => ⁅D, X⁆
      map_add' := fun X Y => lie_add D X Y
      map_smul' := fun t X => lie_smul t D X }
  let E (k : ℤ) := T.eigenspace (k : ℝ)
  let K : Set ℤ := {k | 0 < k ∧ T.HasEigenvalue (k : ℝ)}
  have hk : K.Finite :=
    ((End.finite_hasEigenvalue T).preimage (Int.cast_injective (α := ℝ)).injOn).inter_of_right
      {k | 0 < k}
  let : Fintype K := hk.fintype
  let b (k : K) := finBasis ℝ (E k.val)
  let I := Σ k : K, Fin (finrank ℝ (E k.val))
  have lift (k : K) (i : Fin (finrank ℝ (E k.val))) :
      ∃ Y : E (1 - k.val), ∀ X : E k.val, f ⁅X.val, Y.val⁆ = (b k).coord i X := by
    apply GradedPair.lift_coord
    intro X hX hn
    obtain ⟨Y, hY, hne⟩ := h _ k.prop.1 X (End.mem_eigenspace_iff.mp hX) hn
    exact ⟨Y, End.mem_eigenspace_iff.mpr hY, hne⟩
  choose y hy using lift
  let w (i : I) := i.1.val
  let X (i : I) := (b i.1 i.2).val
  let Y (i : I) := (y i.1 i.2).val
  have pair (i j : I) (hw : w i = w j) : f ⁅X i, Y j⁆ = if i = j then 1 else 0 := by
    obtain ⟨k, i⟩ := i
    obtain ⟨l, j⟩ := j
    obtain rfl : k = l := Subtype.ext hw
    change f ⁅(b k i).val, (y k j).val⁆ = _
    rw [hy, Basis.coord_apply, Basis.repr_self, Finsupp.single_apply]
    by_cases he : i = j
    · subst j
      rw [ite_eq_left rfl, ite_eq_left rfl]
    · have hn : (⟨k, i⟩ : I) ≠ ⟨k, j⟩ := fun h =>
        he (eq_of_heq (Sigma.mk.inj h).2)
      rw [ite_eq_right he, ite_eq_right hn]
  let e := (Fintype.equivFin I).symm
  let g := (Tuple.sort (w ∘ e)).trans e
  refine ⟨_, w ∘ g, X ∘ g, Y ∘ g, Tuple.monotone_sort (w ∘ e),
    fun i => (g i).1.prop.1, ?_, ?_, ?_, ?_⟩
  · intro i
    exact End.mem_eigenspace_iff.mp (b (g i).1 (g i).2).prop
  · intro i
    exact End.mem_eigenspace_iff.mp (y (g i).1 (g i).2).prop
  · intro k hp Z hZ
    by_cases hz : Z = 0
    · exact hz.symm ▸ Submodule.zero_mem _
    have hmem : Z ∈ E k := End.mem_eigenspace_iff.mpr hZ
    let a : K := ⟨k, hp, End.hasEigenvalue_of_hasEigenvector ⟨hmem, hz⟩⟩
    let z : E a.val := ⟨Z, hmem⟩
    have eq := congrArg (E a.val).subtype ((b a).sum_repr z)
    rw [map_sum] at eq
    change (E a.val).subtype z ∈ _
    rw [← eq]
    refine Submodule.sum_mem _ fun i _ => ?_
    rw [map_smul]
    apply Submodule.smul_mem
    apply Submodule.subset_span
    refine ⟨g.symm ⟨a, i⟩, by simp [w, a], ?_⟩
    rw [Function.comp_apply, g.apply_symm_apply]
    rfl
  · intro i j hij
    simpa only [Function.comp_apply, Equiv.apply_eq_iff_eq] using pair (g i) (g j) hij

end Langlands.RealReductive
