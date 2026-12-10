import Langlands.Algebra.HyperplaneProductHarmonic
import Mathlib.Data.Set.Finite.Range
import Mathlib.LinearAlgebra.RootSystem.Defs

/-! # The harmonic polynomial of root lines -/

open Function Module Set Submodule

set_option autoImplicit false

namespace Langlands.LinearAlgebra

open Langlands.Algebra

variable {K M N ρ : Type*} [Field K] [CharZero K]
  [AddCommGroup M] [Module K M] [AddCommGroup N] [Module K N]
  (P : RootPairing ρ K M N)

/-- The lines spanned by roots, with one index for each distinct line. -/
def RootLines : Type _ := range (fun i : ρ ↦ K ∙ P.root i)

noncomputable instance [Finite ρ] : Fintype (RootLines P) :=
  (Set.finite_range (fun i : ρ ↦ K ∙ P.root i)).fintype

/-- A root representing the line. -/
noncomputable def rootLineRepresentative (x : RootLines P) : ρ := x.2.choose

omit [CharZero K] in
theorem span_rootLineRepresentative (x : RootLines P) :
    K ∙ P.root (rootLineRepresentative P x) = x.1 :=
  x.2.choose_spec

/-- Pull back a representative root through the perfect pairing to a defining form. -/
noncomputable def rootLineForm (x : RootLines P) : N →ₗ[K] K :=
  P.root' (rootLineRepresentative P x)

theorem rootLineForm_ne_zero (x : RootLines P) : rootLineForm P x ≠ 0 :=
  P.root'_ne_zero (rootLineRepresentative P x)

theorem rootLineForm_pairwise_not_smul :
    Pairwise fun i j : RootLines P ↦ ∀ a : K, rootLineForm P j ≠ a • rootLineForm P i := by
  intro i j hij a h
  have ha : a ≠ 0 := by
    rintro rfl
    rw [zero_smul] at h
    exact rootLineForm_ne_zero P j h
  have hr : P.root (rootLineRepresentative P j) = a • P.root (rootLineRepresentative P i) := by
    apply P.toLinearMap.toPerfPair.injective
    change P.toLinearMap (P.root (rootLineRepresentative P j)) =
      P.toLinearMap (a • P.root (rootLineRepresentative P i))
    rw [map_smul]
    exact h
  apply hij
  apply Subtype.ext
  rw [← span_rootLineRepresentative P i, ← span_rootLineRepresentative P j,
    hr, span_singleton_smul_eq (isUnit_iff_ne_zero.mpr ha)]

private noncomputable def reflectionRootLine (i : ρ) (x : RootLines P) : RootLines P :=
  ⟨x.1.map (P.reflection i).toLinearMap, P.reflectionPerm i (rootLineRepresentative P x), by
    change K ∙ P.root (P.reflectionPerm i (rootLineRepresentative P x)) = _
    rw [← span_rootLineRepresentative P x, Submodule.map_span, Set.image_singleton,
      LinearEquiv.coe_coe, P.root_reflectionPerm]⟩

omit [CharZero K] in
private theorem reflectionRootLine_involutive (i : ρ) : Involutive (reflectionRootLine P i) := by
  intro x
  apply Subtype.ext
  change (x.1.map (P.reflection i).toLinearMap).map (P.reflection i).toLinearMap = x.1
  rw [← Submodule.map_comp, show (P.reflection i).toLinearMap.comp (P.reflection i).toLinearMap =
      LinearMap.id from LinearMap.ext (P.reflection_same i), Submodule.map_id]

omit [CharZero K] in
private theorem rootLineForm_comp_coreflection (i : ρ) (x : RootLines P) :
    (rootLineForm P x).comp (P.coreflection i).toLinearMap =
      P.toLinearMap (P.reflection i (P.root (rootLineRepresentative P x))) := by
  ext y
  change P.toLinearMap (P.root (rootLineRepresentative P x)) (P.coreflection i y) = _
  rw [P.coreflection_apply, P.reflection_apply, map_sub, map_sub,
    LinearMap.sub_apply, map_smul, map_smul, LinearMap.smul_apply, smul_eq_mul, smul_eq_mul]
  congr 1
  exact mul_comm _ _

omit [CharZero K] in
private theorem rootLineForm_coreflection_perm (i : ρ) :
    ∃ (e : Equiv.Perm (RootLines P)) (a : RootLines P → K),
      ∀ j, (rootLineForm P j).comp (P.coreflection i).toLinearMap = a j • rootLineForm P (e j) := by
  let e := Equiv.ofBijective (reflectionRootLine P i) (reflectionRootLine_involutive P i).bijective
  have h (j : RootLines P) :
      ∃ a : K, P.reflection i (P.root (rootLineRepresentative P j)) =
        a • P.root (rootLineRepresentative P (e j)) := by
    have hmem : P.reflection i (P.root (rootLineRepresentative P j)) ∈
        K ∙ P.root (rootLineRepresentative P (e j)) := by
      rw [span_rootLineRepresentative P (e j)]
      change (P.reflection i).toLinearMap (P.root (rootLineRepresentative P j)) ∈
        j.1.map (P.reflection i).toLinearMap
      apply Submodule.mem_map_of_mem
      rw [← span_rootLineRepresentative P j]
      exact mem_span_singleton_self _
    obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.mp hmem
    exact ⟨a, ha.symm⟩
  choose a ha using h
  refine ⟨e, a, fun j ↦ ?_⟩
  rw [rootLineForm_comp_coreflection P i j, ha j, map_smul]
  rfl

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] [Finite ρ]

/-- A product with one representative root form per root line is harmonic
for any nondegenerate form preserved by the coroot reflections. -/
theorem bilinFormPolynomialLaplacian_rootLineProduct_eq_zero
    (coord : Basis ι K N) (B : LinearMap.BilinForm K N) (hB : B.Nondegenerate)
    (b : Basis κ K N) (hPres : ∀ i x y, B (P.coreflection i x) (P.coreflection i y) = B x y) :
    bilinFormPolynomialLaplacian coord B hB b (hyperplaneProductPolynomial coord (rootLineForm P)) =
      0 := by
  let A (i : RootLines P) : B.IsometryEquiv B :=
    ⟨P.coreflection (rootLineRepresentative P i), hPres (rootLineRepresentative P i)⟩
  apply bilinFormPolynomialLaplacian_hyperplaneProduct_eq_zero coord B hB b (rootLineForm P)
    (fun i ↦ P.coroot (rootLineRepresentative P i)) A (rootLineForm_ne_zero P)
    (rootLineForm_pairwise_not_smul P)
  · intro i
    exact P.root_coroot_two (rootLineRepresentative P i)
  · intro i
    apply LinearMap.ext
    intro x
    exact P.coreflection_apply (rootLineRepresentative P i) x
  · intro i
    exact rootLineForm_coreflection_perm P (rootLineRepresentative P i)

end Langlands.LinearAlgebra
