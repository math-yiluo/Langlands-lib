import Langlands.LinearAlgebra.JordanChevalleyFunctoriality
import Mathlib.LinearAlgebra.Eigenspace.Minpoly
import Mathlib.RingTheory.Flat.Basic

/-! # Semisimplicity for an intertwiner with scalar kernel -/

open Polynomial Module Module.End

namespace Langlands.LinearAlgebra

variable {k V W : Type*} [Field k] [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]

/-- The map intertwines two operators and the source operator is scalar on the kernel. -/
def HasScalarKernel (T : End k V) (U : End k W) (p : V →ₗ[k] W) (a : k) : Prop :=
  U.comp p = p.comp T ∧ ∀ x, p x = 0 → T x = a • x

namespace HasScalarKernel

variable {T : End k V} {U : End k W} {p : V →ₗ[k] W} {a : k}

theorem baseChange (h : HasScalarKernel T U p a) (L : Type*) [Field L] [Algebra k L] :
    HasScalarKernel (T.baseChange L) (U.baseChange L) (p.baseChange L) (algebraMap k L a) := by
  refine ⟨by rw [← LinearMap.baseChange_comp, h.1, LinearMap.baseChange_comp], ?_⟩
  let i := (LinearMap.ker p).subtype
  have hi : T.comp i = a • i := LinearMap.ext fun x => h.2 _ x.property
  have he : Function.Exact (i.baseChange L) (p.baseChange L) :=
    Module.Flat.lTensor_exact L (LinearMap.exact_subtype_ker_map p)
  intro x hx
  obtain ⟨y, rfl⟩ := (he x).mp hx
  rw [← LinearMap.comp_apply, ← LinearMap.baseChange_comp, hi, LinearMap.baseChange_smul,
    LinearMap.smul_apply, algebraMap_smul]

lemma map_eigenvector (h : HasScalarKernel T U p a) {z : k} {x : V} (hx : T x = z • x) :
    U (p x) = z • p x := by
  change (U.comp p) x = _
  rw [h.1, LinearMap.comp_apply, hx, map_smul]

theorem eigenspace_eq_ker (h : HasScalarKernel T U p a) (ha : ¬ U.HasEigenvalue a) :
    T.eigenspace a = LinearMap.ker p := by
  ext x
  rw [mem_eigenspace_iff, LinearMap.mem_ker]
  refine ⟨fun hx => ?_, h.2 x⟩
  by_contra hn
  exact ha (hasEigenvalue_of_hasEigenvector (hasEigenvector_iff.mpr ⟨mem_eigenspace_iff.mpr (h.map_eigenvector hx), hn⟩))

theorem eigenvalue_or (h : HasScalarKernel T U p a) {z : k} (hz : T.HasEigenvalue z) :
    z = a ∨ U.HasEigenvalue z := by
  obtain ⟨x, hx⟩ := hz.exists_hasEigenvector
  obtain ⟨hm, hn⟩ := hasEigenvector_iff.mp hx
  have he := mem_eigenspace_iff.mp hm
  by_cases hp : p x = 0
  · exact Or.inl (smul_left_injective k hn (he.symm.trans (h.2 x hp)))
  · exact Or.inr (hasEigenvalue_of_hasEigenvector (hasEigenvector_iff.mpr ⟨mem_eigenspace_iff.mpr (h.map_eigenvector he), hp⟩))

/-- A scalar kernel preserves semisimplicity when its scalar is absent from the spectrum
of the finite-dimensional target. No surjectivity is required. -/
theorem isSemisimple [FiniteDimensional k W] (h : HasScalarKernel T U p a)
    (hU : U.IsSemisimple) (ha : ¬ U.HasEigenvalue a) : T.IsSemisimple := by
  have hi := irreducible_X_sub_C a
  have hc : IsRelPrime (X - C a) (minpoly k U) :=
    hi.isRelPrime_iff_not_dvd.mpr fun hd => ha (hasEigenvalue_of_isRoot (dvd_iff_isRoot.mp hd))
  apply isSemisimple_of_squarefree_aeval_eq_zero
    (squarefree_mul_iff.mpr ⟨hc, hi.squarefree, hU.minpoly_squarefree⟩)
  ext x
  have hx : p (aeval T (minpoly k U) x) = 0 := by
    rw [← LinearMap.comp_apply, ← aeval_intertwines p h.1, minpoly.aeval]
    rfl
  rw [map_mul, map_sub, aeval_X, aeval_C, mul_apply, LinearMap.sub_apply,
    Module.algebraMap_end_apply, h.2 _ hx, sub_self]
  rfl

end HasScalarKernel
end Langlands.LinearAlgebra
