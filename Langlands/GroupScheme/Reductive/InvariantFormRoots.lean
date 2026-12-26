import Langlands.GroupScheme.Reductive.SplitKillingForm
import Langlands.GroupScheme.Lie.TorusRegularElement
import Langlands.Algebra.WeightInvariantForm

/-! # Invariant forms on the Lie algebra of a split reductive group

Let `G` be a connected reductive group over a field `k` of characteristic zero, `i : T → G` a
split maximal torus with root datum `P`, and `D` a bilinear form on `𝔤 = Lie(G)(k)` that is
invariant under the adjoint action of `𝔤` on itself: `D([z, x], y) + D(x, [z, y]) = 0`.

* `D` pairs the weight spaces `𝔤_a` and `𝔤_b` trivially unless `a + b = 0` (`orth`).
* If `D` is symmetric and vanishes on the zero weight space `𝔱 = 𝔤_0`, then `D = 0`
  (`eq_zero_of_toral`).
* If `D` is symmetric and nondegenerate on `𝔱`, then `D` is nondegenerate
  (`nondegenerate_of_toral`); it suffices to test against the tangent vectors of the
  cocharacters (`nondegenerate_of_corootVector`).

The key identity is `D([e, f], H_ν) = ⟨a, ν⟩ D(f, e)` for `e ∈ 𝔤_a` and the tangent vector `H_ν`
of a cocharacter `ν` (`apply_lie_corootVector`), applied to opposite root vectors with
`[e, f] = H_r` (`SplitKillingForm.exists_rootPair`).
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry RootPairing
open scoped CategoryTheory.MonObj Langlands.GroupScheme.Lie.FieldLie

namespace Langlands.GroupScheme.InvariantFormRoots

open Langlands.GroupScheme.Lie LieAlgebra Langlands.GroupScheme.SplitKillingForm

set_option maxHeartbeats 1000000
set_option maxRecDepth 4096

variable {k : Type u} [Field k] {G : GroupScheme (Spec (CommRingCat.of k))}
  [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom]
  {T : CommGroupScheme (Spec (CommRingCat.of k))}

local notation "L" => Additive (lieKernel G k)

omit [LocallyOfFiniteType G.X.hom] in
/-- The tangent vector of a cocharacter lies in the zero weight space. -/
theorem corootVector_mem (i : T.toGrp ⟶ G) (ν : cocharacterLattice T) :
    corootVector i ν ∈ weightSpace i 0 := by
  have h : corootVector i ν = Additive.ofMul (targetMap i k
      (targetMap (CommGroupScheme.groupHom ν) k (gmInfinitesimal 1))) :=
    congrArg Additive.ofMul (Subtype.ext (Category.assoc _ _ _).symm)
  rw [h]
  exact targetMap_mem_weightSpace_zero i _

variable [CharZero k]

omit [CharZero k] in
/-- `D([e, f], H_ν) = ⟨a, ν⟩ D(f, e)` for an invariant form `D` and `e ∈ 𝔤_a`. -/
theorem apply_lie_corootVector (i : T.toGrp ⟶ G) (D : LinearMap.BilinForm k L)
    (hD : ∀ z x y : L, D ⁅z, x⁆ y + D x ⁅z, y⁆ = 0) {a : characterLattice T} {e : L}
    (he : e ∈ weightSpace i a) (f : L) (ν : cocharacterLattice T) :
    D ⁅e, f⁆ (corootVector i ν) = (latticePairing T a ν : k) * D f e := by
  have h1 := hD e f (corootVector i ν)
  have h2 : ⁅corootVector i ν, e⁆ = (latticePairing T a ν : k) • e :=
    lie_cocharacterLieVector_of_mem_torusWeight i ν a he
  have h3 : ⁅e, corootVector i ν⁆ = -⁅corootVector i ν, e⁆ := (lie_skew _ _).symm
  rw [h3, h2, map_neg, map_smul, smul_eq_mul] at h1
  linear_combination h1

/-- **Orthogonality of weight spaces.** An invariant form pairs `𝔤_a` and `𝔤_b` trivially
when `a + b ≠ 0`. -/
theorem orth (hT : IsSplitTorus T.toGrp) (i : T.toGrp ⟶ G) (D : LinearMap.BilinForm k L)
    (hD : ∀ z x y : L, D ⁅z, x⁆ y + D x ⁅z, y⁆ = 0) {a b : characterLattice T} {x y : L}
    (hx : x ∈ weightSpace i a) (hy : y ∈ weightSpace i b) (hab : a + b ≠ 0) : D x y = 0 := by
  obtain ⟨ν, hν⟩ := hT.exists_regular_on_finite {a + b} (Set.finite_singleton _)
    (fun c hc => (Set.mem_singleton_iff.mp hc).symm ▸ hab)
  have hα : ⁅corootVector i ν, x⁆ = (latticePairing T a ν : k) • x :=
    lie_cocharacterLieVector_of_mem_torusWeight i ν a hx
  have hβ : ⁅corootVector i ν, y⁆ = (latticePairing T b ν : k) • y :=
    lie_cocharacterLieVector_of_mem_torusWeight i ν b hy
  have hi := hD (corootVector i ν) x y
  rw [hα, hβ, map_smul, LinearMap.smul_apply, map_smul, smul_eq_mul, smul_eq_mul] at hi
  have hprod : (latticePairing T (a + b) ν : k) * D x y = 0 := by
    rw [map_add, LinearMap.add_apply, Int.cast_add]
    linear_combination hi
  exact (mul_eq_zero.mp hprod).resolve_left (Int.cast_ne_zero.mpr (hν _ rfl))

omit [CharZero k] [LocallyOfFiniteType G.X.hom] in
/-- Every weight space with nonzero weight and nonzero dimension is a root space. -/
theorem eq_zero_or_mem_range {i : T.toGrp ⟶ G} {J : Type u}
    {P : RootDatum J (characterLattice T) (cocharacterLattice T)} (hP : IsRootDatumOf i P)
    (a : characterLattice T) (ha : weightSpace i a ≠ ⊥) : a = 0 ∨ a ∈ Set.range P.root := by
  by_cases h0 : a = 0
  · exact Or.inl h0
  · have : a ∈ roots i := ⟨h0, ha⟩
    rw [← hP.2.1] at this
    exact Or.inr this

/-- The tangent vector `H_r` of a coroot is nonzero. -/
theorem corootVector_coroot_ne_zero (hG : IsConnectedReductive G) (hT : IsSplitTorus T.toGrp)
    (i : T.toGrp ⟶ G) (hi : IsMaximalTorus i) {J : Type u}
    (P : RootDatum J (characterLattice T) (cocharacterLattice T)) (hP : IsRootDatumOf i P)
    (r : J) : corootVector i (P.coroot r) ≠ 0 := by
  have hne : weightSpace i (P.root r) ≠ ⊥ := by
    intro h
    have := finrank_weightSpace_root hG hT i hi P hP r
    rw [h, finrank_bot] at this
    exact zero_ne_one this
  obtain ⟨e, he, he0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
  intro hH
  have h2 : ⁅corootVector i (P.coroot r), e⁆ =
      (latticePairing T (P.root r) (P.coroot r) : k) • e :=
    lie_cocharacterLieVector_of_mem_torusWeight i (P.coroot r) (P.root r) he
  rw [hH, zero_lie, latticePairing_root_coroot hP, pairing_same] at h2
  have : (2 : k) • e = 0 := by exact_mod_cast h2.symm
  rcases smul_eq_zero.mp this with h | h
  · exact two_ne_zero h
  · exact he0 h

/-- **Vanishing.** A symmetric invariant form vanishing on the zero weight space is zero. -/
theorem eq_zero_of_toral (hG : IsConnectedReductive G) (hT : IsSplitTorus T.toGrp)
    (i : T.toGrp ⟶ G) (hi : IsMaximalTorus i) {J : Type u}
    (P : RootDatum J (characterLattice T) (cocharacterLattice T)) (hP : IsRootDatumOf i P)
    (D : LinearMap.BilinForm k L) (hDs : D.IsSymm)
    (hD : ∀ z x y : L, D ⁅z, x⁆ y + D x ⁅z, y⁆ = 0)
    (h0 : ∀ x ∈ weightSpace i 0, ∀ y ∈ weightSpace i 0, D x y = 0) : D = 0 := by
  classical
  refine Langlands.Algebra.WeightInvariantForm.eq_zero
    (isInternal_weightSpace_of_isSplitTorus k G T hT i) D (orth hT i D hD) (Set.range P.root)
    (eq_zero_or_mem_range hP) ?_ ?_ h0
  · rintro _ ⟨j, rfl⟩
    exact finrank_weightSpace_root hG hT i hi P hP j
  · rintro _ ⟨r, rfl⟩
    obtain ⟨e, he, f, -, hef⟩ := exists_rootPair hG hT i hi P hP r
    refine ⟨e, he, fun he0 => ?_, fun f' hf' => ?_⟩
    · rw [he0, zero_lie] at hef
      exact corootVector_coroot_ne_zero hG hT i hi P hP r hef.symm
    · have hm : ⁅e, f'⁆ ∈ weightSpace i 0 := by
        simpa using lie_mem_weightSpace_add i he hf'
      have h := apply_lie_corootVector i D hD he f' (P.coroot r)
      rw [h0 _ hm _ (corootVector_mem i _), latticePairing_root_coroot hP, pairing_same] at h
      have h2 : D f' e = 0 := by
        have : (2 : k) * D f' e = 0 := by exact_mod_cast h.symm
        exact (mul_eq_zero.mp this).resolve_left two_ne_zero
      rw [← hDs.eq]
      exact h2

/-- **Nondegeneracy.** A symmetric invariant form that is nondegenerate on the zero weight
space is nondegenerate. -/
theorem nondegenerate_of_toral (hG : IsConnectedReductive G) (hT : IsSplitTorus T.toGrp)
    (i : T.toGrp ⟶ G) (hi : IsMaximalTorus i) {J : Type u}
    (P : RootDatum J (characterLattice T) (cocharacterLattice T)) (hP : IsRootDatumOf i P)
    (D : LinearMap.BilinForm k L) (hDs : D.IsSymm)
    (hD : ∀ z x y : L, D ⁅z, x⁆ y + D x ⁅z, y⁆ = 0)
    (h0 : ∀ x ∈ weightSpace i 0, (∀ y ∈ weightSpace i 0, D x y = 0) → x = 0) :
    D.Nondegenerate := by
  classical
  refine Langlands.Algebra.WeightInvariantForm.nondegenerate_of_separatingLeft hDs ?_
  refine Langlands.Algebra.WeightInvariantForm.separatingLeft
    (isInternal_weightSpace_of_isSplitTorus k G T hT i) D (orth hT i D hD) (Set.range P.root)
    (eq_zero_or_mem_range hP) ?_ ?_ h0
  · rintro _ ⟨j, rfl⟩
    exact finrank_weightSpace_root hG hT i hi P hP j
  · rintro _ ⟨r, rfl⟩
    by_contra hcon
    push Not at hcon
    obtain ⟨e, he, f, hf, hef⟩ := exists_rootPair hG hT i hi P hP r
    refine corootVector_coroot_ne_zero hG hT i hi P hP r
      (h0 _ (corootVector_mem i _) fun y hy => ?_)
    have h1 := hD e f y
    have hye : ⁅y, e⁆ ∈ weightSpace i (P.root r) := by
      simpa using lie_mem_weightSpace_add i hy he
    have h3 : ⁅e, y⁆ = -⁅y, e⁆ := (lie_skew _ _).symm
    have h4 : D f ⁅y, e⁆ = 0 := by
      rw [← hDs.eq]
      exact hcon _ hye f hf
    rw [h3, map_neg, h4, neg_zero, add_zero, hef] at h1
    exact h1

/-- **Nondegeneracy, tested on cocharacters.** A symmetric invariant form that is nondegenerate
on the zero weight space, tested against the tangent vectors of the cocharacters, is
nondegenerate. -/
theorem nondegenerate_of_corootVector (hG : IsConnectedReductive G) (hT : IsSplitTorus T.toGrp)
    (i : T.toGrp ⟶ G) (hi : IsMaximalTorus i) {J : Type u}
    (P : RootDatum J (characterLattice T) (cocharacterLattice T)) (hP : IsRootDatumOf i P)
    (D : LinearMap.BilinForm k L) (hDs : D.IsSymm)
    (hD : ∀ z x y : L, D ⁅z, x⁆ y + D x ⁅z, y⁆ = 0)
    (h0 : ∀ x ∈ weightSpace i 0, (∀ ν, D x (corootVector i ν) = 0) → x = 0) :
    D.Nondegenerate := by
  classical
  refine Langlands.Algebra.WeightInvariantForm.nondegenerate_of_separatingLeft hDs ?_
  refine Langlands.Algebra.WeightInvariantForm.separatingLeft
    (isInternal_weightSpace_of_isSplitTorus k G T hT i) D (orth hT i D hD) (Set.range P.root)
    (eq_zero_or_mem_range hP) ?_ ?_ fun x hx hxy => h0 x hx fun ν => hxy _ (corootVector_mem i ν)
  · rintro _ ⟨j, rfl⟩
    exact finrank_weightSpace_root hG hT i hi P hP j
  · rintro _ ⟨r, rfl⟩
    obtain ⟨e, he, f, hf, hef⟩ := exists_rootPair hG hT i hi P hP r
    refine ⟨e, he, f, hf, fun hzero => corootVector_coroot_ne_zero hG hT i hi P hP r ?_⟩
    refine h0 _ (corootVector_mem i _) fun ν => ?_
    rw [← hef, apply_lie_corootVector i D hD he f ν, ← hDs.eq, hzero, mul_zero]

end Langlands.GroupScheme.InvariantFormRoots
