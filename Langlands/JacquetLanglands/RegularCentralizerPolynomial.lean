import Langlands.JacquetLanglands.MatchingCentralizers
import Mathlib.RingTheory.PowerBasis

/-!
# Centralizers of matching regular elements consist of polynomials

For a regular elliptic `g ∈ GL_n(F)` every matrix commuting with `g` is a polynomial in `g`.
For a matching unit `g'` of a central division algebra, every element commuting with `g'` is
a polynomial in `g'`, and the isomorphisms `Corresponds.centralizerAlgebraEquiv` and
`Corresponds.centralizerEquiv` send `P(g)` to `P(g')` for every polynomial `P`.
-/

noncomputable section

set_option autoImplicit false

namespace Langlands.JacquetLanglands

open Langlands.BaseChange (glCentralizer adjointDefect mem_ker_adjointDefect_iff
  finrank_ker_adjointDefect)
open Langlands.CentralSimple
open _root_.Polynomial

universe u

section Split

variable {F : Type u} [Field F] {n : ℕ}

private theorem nonempty_fin_of_isRegularElliptic {g : GeneralLinear n F}
    (hg : IsRegularElliptic g) : Nonempty (Fin n) := by
  have hn := natDegree_pos_iff_degree_pos.mpr (Polynomial.degree_pos_of_irreducible hg.2)
  rw [Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin] at hn
  exact ⟨⟨0, hn⟩⟩

/-- Every matrix commuting with a regular elliptic element of `GL_n(F)` is a polynomial in
it. -/
theorem exists_aeval_eq_of_commute_regularElliptic (g : GeneralLinear n F)
    (hg : IsRegularElliptic g) (x : Matrix (Fin n) (Fin n) F) (hx : Commute x g.val) :
    ∃ P : F[X], aeval g.val P = x := by
  let : Nonempty (Fin n) := nonempty_fin_of_isRegularElliptic hg
  have hmin : g.val.charpoly = minpoly F g.val :=
    minpoly.eq_of_irreducible_of_monic hg.2 (Matrix.aeval_self_charpoly g.val)
      (Matrix.charpoly_monic g.val)
  have hdeg : (minpoly F g.val).natDegree = n := by
    rw [← hmin, Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin]
  let b : Fin (minpoly F g.val).natDegree → Matrix (Fin n) (Fin n) F := fun i => g.val ^ (i : ℕ)
  have hb : LinearIndependent F b := linearIndependent_pow g.val
  have hle : Submodule.span F (Set.range b) ≤ (adjointDefect g).ker := by
    rw [Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    exact (mem_ker_adjointDefect_iff g _).mpr ((Commute.refl g.val).pow_left _)
  have heq : Submodule.span F (Set.range b) = (adjointDefect g).ker := by
    apply Submodule.eq_of_le_of_finrank_le hle
    rw [finrank_span_eq_card hb, Fintype.card_fin, hdeg, finrank_ker_adjointDefect g hg.1]
  have hxmem : x ∈ Submodule.span F (Set.range b) := by
    rw [heq]
    exact (mem_ker_adjointDefect_iff g x).mpr hx
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun F).mp hxmem
  refine ⟨∑ i, Polynomial.C (c i) * X ^ (i : ℕ), ?_⟩
  rw [map_sum, ← hc]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_mul, aeval_C, map_pow, aeval_X, Algebra.algebraMap_eq_smul_one, smul_mul_assoc,
    one_mul]

end Split

section Matching

variable {F : Type u} [Field F] [CharZero F] {D : Type u} [DivisionRing D] [Algebra F D]
  [FiniteDimensional F D] [Algebra.IsCentral F D] {n : ℕ} {g : GeneralLinear n F} {g' : Dˣ}

/-- The isomorphism of centralizer algebras of matching elements sends `P(g)` to `P(g')`. -/
theorem Corresponds.centralizerAlgebraEquiv_aeval (h : Corresponds F D g g') (P : F[X])
    (x : Subalgebra.centralizer F {g.val}) (hx : x.val = aeval g.val P) :
    (h.centralizerAlgebraEquiv x).val = aeval g'.val P := by
  let A := Subalgebra.centralizer F ({g.val} : Set (Matrix (Fin n) (Fin n) F))
  let B := Subalgebra.centralizer F ({g'.val} : Set D)
  let gA : A := ⟨g.val, (Subalgebra.mem_centralizer_iff F).mpr fun y hy => by
    rw [Set.mem_singleton_iff.mp hy]⟩
  let gB : B := ⟨g'.val, (Subalgebra.mem_centralizer_iff F).mpr fun y hy => by
    rw [Set.mem_singleton_iff.mp hy]⟩
  have hxA : x = aeval gA P := by
    apply Subtype.ext
    rw [hx]
    exact aeval_algHom_apply A.val gA P
  have hg : h.centralizerAlgebraEquiv gA = gB :=
    Subtype.ext (h.centralizerAlgebraEquiv_apply_of_val_eq gA rfl)
  rw [hxA]
  have hmap : h.centralizerAlgebraEquiv (aeval gA P) = aeval gB P := by
    rw [← hg]
    exact (aeval_algHom_apply h.centralizerAlgebraEquiv.toAlgHom gA P).symm
  rw [hmap]
  exact (aeval_algHom_apply B.val gB P).symm

/-- Every element of the division algebra commuting with a regular unit matching a regular
elliptic matrix is a polynomial in it. -/
theorem Corresponds.exists_aeval_eq_of_commute (h : Corresponds F D g g') (y : D)
    (hy : Commute y g'.val) : ∃ P : F[X], aeval g'.val P = y := by
  let B := Subalgebra.centralizer F ({g'.val} : Set D)
  let yB : B := ⟨y, (Subalgebra.mem_centralizer_iff F).mpr fun z hz => by
    rw [Set.mem_singleton_iff.mp hz]
    exact hy.eq.symm⟩
  let x := h.centralizerAlgebraEquiv.symm yB
  have hxc : Commute x.val g.val :=
    ((Subalgebra.mem_centralizer_iff F).mp x.property g.val (Set.mem_singleton _)).symm
  obtain ⟨P, hP⟩ := exists_aeval_eq_of_commute_regularElliptic g h.1 x.val hxc
  refine ⟨P, ?_⟩
  have key := h.centralizerAlgebraEquiv_aeval P x hP.symm
  rw [show h.centralizerAlgebraEquiv x = yB from h.centralizerAlgebraEquiv.apply_symm_apply yB]
    at key
  exact key.symm

end Matching

section Topology

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [CharZero F]
  {D : Type u} [DivisionRing D] [Algebra F D] [FiniteDimensional F D]
  [Algebra.IsCentral F D] [TopologicalSpace D] [IsModuleTopology F D]
  {n : ℕ} {g : GeneralLinear n F} {g' : Dˣ}

/-- The isomorphism of the centralizers of matching elements sends `P(g)` to `P(g')`. -/
theorem Corresponds.centralizerEquiv_apply_aeval (h : Corresponds F D g g') (P : F[X])
    (u : glCentralizer g) (hu : u.val.val = aeval g.val P) :
    (h.centralizerEquiv u).val.val = aeval g'.val P := by
  have hmem : u.val.val ∈ Subalgebra.centralizer F ({g.val} : Set (Matrix (Fin n) (Fin n) F)) := by
    refine (Subalgebra.mem_centralizer_iff F).mpr fun y hy => ?_
    rw [Set.mem_singleton_iff.mp hy, hu]
    have hc : Commute (aeval g.val (X : F[X])) (aeval g.val P) :=
      (Polynomial.commute_X P).map (aeval g.val)
    rw [aeval_X] at hc
    exact hc.eq
  have he : (h.centralizerEquiv u).val.val = (h.centralizerAlgebraEquiv ⟨u.val.val, hmem⟩).val :=
    rfl
  rw [he]
  exact h.centralizerAlgebraEquiv_aeval P ⟨u.val.val, hmem⟩ hu

end Topology

end Langlands.JacquetLanglands
