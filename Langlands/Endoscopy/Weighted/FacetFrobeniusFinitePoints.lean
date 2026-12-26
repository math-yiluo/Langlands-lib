import Langlands.Endoscopy.Weighted.FacetFrobeniusDescent
import Langlands.GroupScheme.ComponentGaloisContinuityProof
import Langlands.GroupScheme.GaloisPointDescent
import Langlands.GroupScheme.Lie.GaloisFixedDescent

/-! # Frobenius-periodic points and Frobenius-fixed Lie vectors over a finite field -/

noncomputable section

open CategoryTheory AlgebraicGeometry Polynomial
open scoped CategoryTheory.MonObj

namespace Langlands.Endoscopy.Weighted.Facet

universe u

open Langlands.GroupScheme Langlands.AlgebraicGeometry.PointTopology

variable {k : Type u} [Field k] [Finite k]

local notation "kbar" => AlgebraicClosure k

/-- A power of the arithmetic Frobenius raises to a power of the cardinality. -/
theorem arithmeticFrobenius_pow_apply (m : ℕ) (x : kbar) :
    (arithmeticFrobenius k ^ m) x = x ^ (Nat.card k ^ m) := by
  let := Fintype.ofFinite k
  rw [Nat.card_eq_fintype_card, AlgEquiv.coe_pow]
  exact congrFun (FiniteField.coe_frobeniusAlgEquivOfAlgebraic_iterate k kbar m) x

/-- The elements of the algebraic closure fixed by the arithmetic Frobenius lie in `k`. -/
theorem mem_range_algebraMap_of_frobenius {r : kbar} (hr : arithmeticFrobenius k r = r) :
    r ∈ Set.range (algebraMap k kbar) := by
  classical
  let := Fintype.ofFinite k
  have hr' : r ^ Fintype.card k = r := hr
  by_contra hn
  let Z : Finset kbar := insert r (Finset.univ.image (algebraMap k kbar))
  have hcard : Z.card = Fintype.card k + 1 := by
    rw [Finset.card_insert_of_notMem, Finset.card_image_of_injective _ (algebraMap k kbar).injective,
      Finset.card_univ]
    simpa using hn
  have hp : (X ^ Fintype.card k - X : kbar[X]) ≠ 0 :=
    FiniteField.X_pow_card_sub_X_ne_zero kbar Fintype.one_lt_card
  have hdeg : (X ^ Fintype.card k - X : kbar[X]).natDegree = Fintype.card k :=
    FiniteField.X_pow_card_sub_X_natDegree_eq kbar Fintype.one_lt_card
  have hZ : Z.val ⊆ (X ^ Fintype.card k - X : kbar[X]).roots := by
    intro z hz
    rw [mem_roots hp, IsRoot.def, eval_sub, eval_pow, eval_X, sub_eq_zero]
    rcases Finset.mem_insert.mp hz with rfl | hz
    · exact hr'
    · obtain ⟨a, -, rfl⟩ := Finset.mem_image.mp hz
      rw [← map_pow, FiniteField.pow_card]
  have := card_le_degree_of_subset_roots hZ
  omega

/-- A positive power of the arithmetic Frobenius fixes a finite intermediate field. -/
theorem arithmeticFrobenius_pow_finrank_mem_fixingSubgroup (E : IntermediateField k kbar)
    [FiniteDimensional k E] :
    arithmeticFrobenius k ^ Module.finrank k E ∈ E.fixingSubgroup := by
  let := Fintype.ofFinite k
  rw [IntermediateField.mem_fixingSubgroup_iff]
  intro x hx
  rw [arithmeticFrobenius_pow_apply]
  have : Finite E := Module.finite_of_finite k
  let := Fintype.ofFinite E
  have h := FiniteField.pow_card (⟨x, hx⟩ : E)
  rw [Module.card_eq_pow_finrank (K := k), ← Nat.card_eq_fintype_card] at h
  simpa using congrArg Subtype.val h

variable (G : GroupScheme (Spec (CommRingCat.of k))) [IsAffineHom G.X.hom]
  [LocallyOfFiniteType G.X.hom]

/-- Every point with values in the algebraic closure is fixed by a positive power of the
arithmetic Frobenius. -/
theorem exists_frobenius_pow_smul_eq (x : G.affinePoints (CommAlgCat.of k kbar)) :
    ∃ m : ℕ, 0 < m ∧ (arithmeticFrobenius k ^ m) • x = x := by
  have : IsAffine G.X.left := isAffine_of_isAffineHom G.X.hom
  have : Algebra.FiniteType k (AffineCoordinateRing k G.X) :=
    (affineCoordinate_finiteType_iff k G.X).mpr inferInstance
  obtain ⟨E, hE, hfix⟩ := IdentityComponent.exists_finite_fixing_algHoms k kbar
    (Index := PUnit.{u + 1}) fun _ => GaloisPoint.coordinates k G kbar x
  refine ⟨Module.finrank k E, Module.finrank_pos, ?_⟩
  apply (GaloisPoint.coordinates k G kbar).injective
  ext a
  change GaloisPoint.coordinates k G kbar (GaloisPoint.conjugate k kbar G _ x) a = _
  rw [GaloisPoint.coordinates_conjugate]
  exact DFunLike.congr_fun
    (hfix _ (arithmeticFrobenius_pow_finrank_mem_fixingSubgroup E) PUnit.unit) a

/-- A positive power of the arithmetic Frobenius has finitely many fixed points. -/
theorem finite_setOf_frobenius_pow_smul_eq {m : ℕ} (hm : 0 < m) :
    {x : G.affinePoints (CommAlgCat.of k kbar) | (arithmeticFrobenius k ^ m) • x = x}.Finite := by
  classical
  have : IsAffine G.X.left := isAffine_of_isAffineHom G.X.hom
  have : Algebra.FiniteType k (AffineCoordinateRing k G.X) :=
    (affineCoordinate_finiteType_iff k G.X).mpr inferInstance
  let := Fintype.ofFinite k
  obtain ⟨s, hs⟩ := Algebra.FiniteType.out (R := k) (A := AffineCoordinateRing k G.X)
  let R : Set kbar := {r | r ^ (Nat.card k ^ m) = r}
  have hR : R.Finite := by
    have hp : (X ^ Fintype.card k ^ m - X : kbar[X]) ≠ 0 :=
      FiniteField.X_pow_card_pow_sub_X_ne_zero kbar hm.ne' Fintype.one_lt_card
    refine ((X ^ Fintype.card k ^ m - X : kbar[X]).roots.toFinset.finite_toSet).subset ?_
    intro r hr
    rw [Finset.mem_coe, Multiset.mem_toFinset, mem_roots hp, IsRoot.def, eval_sub, eval_pow,
      eval_X, sub_eq_zero, ← Nat.card_eq_fintype_card]
    exact hr
  have : Finite R := hR.to_subtype
  let S := {x : G.affinePoints (CommAlgCat.of k kbar) | (arithmeticFrobenius k ^ m) • x = x}
  let F : S → (s → R) := fun x a => ⟨GaloisPoint.coordinates k G kbar x.val a, by
    have h := congrArg (fun y => GaloisPoint.coordinates k G kbar y a) x.property
    change GaloisPoint.coordinates k G kbar (GaloisPoint.conjugate k kbar G _ x.val) a = _ at h
    rw [GaloisPoint.coordinates_conjugate, arithmeticFrobenius_pow_apply] at h
    exact h⟩
  have hF : Function.Injective F := by
    intro x y hxy
    apply Subtype.ext
    apply (GaloisPoint.coordinates k G kbar).injective
    apply AlgHom.ext_of_adjoin_eq_top hs
    intro a ha
    exact congrArg Subtype.val (congrFun hxy ⟨a, ha⟩)
  have : Finite S := Finite.of_injective F hF
  exact Set.toFinite S

/-- Lie vectors over the algebraic closure fixed by the arithmetic Frobenius come from
Lie vectors over `k`. -/
theorem exists_lieKernelMapLinear_eq_of_frobenius (x : Additive (lieKernel G kbar))
    (hx : lieKernelMapLinear G (arithmeticFrobenius k).toAlgHom x = x) :
    ∃ y : Additive (lieKernel G k), lieKernelMapLinear G (Algebra.ofId k kbar) y = x := by
  let c := Lie.finiteCoordinates G
  have hc (j) : c.equiv (CommAlgCat.of k kbar) x j ∈ Set.range (algebraMap k kbar) := by
    apply mem_range_algebraMap_of_frobenius
    have hn :
        c.equiv (CommAlgCat.of k kbar) (lieKernelMapLinear G (arithmeticFrobenius k).toAlgHom x) =
          fun j => arithmeticFrobenius k (c.equiv (CommAlgCat.of k kbar) x j) :=
      c.naturality (CommAlgCat.ofHom (arithmeticFrobenius k).toAlgHom) x
    rw [hx] at hn
    exact congrFun hn.symm j
  let f : Fin (Module.finrank k (Additive (lieKernel G k))) → k := fun j => (hc j).choose
  refine ⟨(c.equiv (CommAlgCat.of k k)).symm f, ?_⟩
  apply (c.equiv (CommAlgCat.of k kbar)).injective
  have hn :
      c.equiv (CommAlgCat.of k kbar)
          (lieKernelMapLinear G (Algebra.ofId k kbar) ((c.equiv (CommAlgCat.of k k)).symm f)) =
        fun j => algebraMap k kbar (c.equiv (CommAlgCat.of k k)
          ((c.equiv (CommAlgCat.of k k)).symm f) j) :=
    c.naturality (CommAlgCat.ofHom (Algebra.ofId k kbar)) _
  exact hn.trans (by
    rw [LinearEquiv.apply_symm_apply]
    funext j
    exact (hc j).choose_spec)

end Langlands.Endoscopy.Weighted.Facet
