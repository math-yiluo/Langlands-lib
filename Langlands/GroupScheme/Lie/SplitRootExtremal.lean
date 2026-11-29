import Langlands.LinearAlgebra.LieExtremalIdentities
import Langlands.GroupScheme.Lie.CocharacterGrading
import Langlands.GroupScheme.Rational.LeviCocharacterLieWeightBasis
import Langlands.GroupScheme.Reductive.Pinning
import Langlands.GroupScheme.Reductive.SplitRootLieLineProof
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.RootSystem.Finite.Lemmas

/-! # Root elements in simply laced split groups are extremal -/

noncomputable section

universe u v w z

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj Langlands.GroupScheme.Lie.FieldLie

namespace Langlands.GroupScheme.Lie

private theorem pairing_reflect_left {J : Type v} {M : Type w} {N : Type z}
    [AddCommGroup M] [AddCommGroup N] (P : RootDatum J M N) (i j a : J) :
    P.pairing (P.reflectionPerm a i) j = P.pairing i j - P.pairing i a * P.pairing a j := by
  change P.toLinearMap (P.root (P.reflectionPerm a i)) (P.coroot j) = _
  rw [P.root_reflectionPerm, P.reflection_apply_root]
  simp only [map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul,
    RootPairing.root_coroot_eq_pairing]

/-- A symmetric Cartan matrix on a base makes the full root-coroot pairing symmetric. -/
theorem rootDatum_pairing_symmetric_of_base {J : Type v} {M : Type w} {N : Type z}
    [Finite J] [AddCommGroup M] [AddCommGroup N] (P : RootDatum J M N) [P.IsReduced]
    (b : P.Base) (hsym : ∀ i ∈ b.support, ∀ j ∈ b.support, P.pairing i j = P.pairing j i)
    (i j : J) : P.pairing i j = P.pairing j i := by
  have hreflect (x y a : J) (hxy : P.pairing x y = P.pairing y x)
      (hxa : P.pairing x a = P.pairing a x) (hay : P.pairing a y = P.pairing y a) :
      P.pairing (P.reflectionPerm a x) y = P.pairing y (P.reflectionPerm a x) := by
    rw [P.pairing_reflectionPerm, pairing_reflect_left, pairing_reflect_left, hxy, hxa, hay, mul_comm]
  have hsimple (x : J) : ∀ y ∈ b.support, P.pairing x y = P.pairing y x := by
    refine b.induction_reflect (p := fun x => ∀ y ∈ b.support, P.pairing x y = P.pairing y x)
      x ?_ hsym ?_
    · intro x hx y hy
      rw [P.pairing_reflectionPerm_self_left, P.pairing_reflectionPerm_self_right, hx y hy]
    · intro x a hx ha y hy
      exact hreflect x y a (hx y hy) (hx a ha) (hsym a ha y hy)
  refine (b.induction_reflect (p := fun x => ∀ y, P.pairing x y = P.pairing y x)
    i ?_ ?_ ?_) j
  · intro x hx y
    rw [P.pairing_reflectionPerm_self_left, P.pairing_reflectionPerm_self_right, hx y]
  · exact fun x hx y => (hsimple y x hx).symm
  · intro x a hx ha y
    exact hreflect x y a (hx y) (hsimple x a ha) (hsimple y a ha).symm

private theorem pairing_bound_of_symmetric {J : Type v} {M : Type w} {N : Type z}
    [Finite J] [AddCommGroup M] [AddCommGroup N] (P : RootDatum J M N) [P.IsReduced]
    (hsym : ∀ i j, P.pairing i j = P.pairing j i) (i j : J) :
    -2 ≤ P.pairing i j ∧ P.pairing i j ≤ 2 := by
  have h := P.pairingIn_pairingIn_mem_set_of_isCrystal_of_isRed i j
  have hval (a b : J) : P.pairingIn ℤ a b = P.pairing a b := P.algebraMap_pairingIn ℤ a b
  rw [hval i j, hval j i, ← hsym i j] at h
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Prod.mk.injEq] at h
  omega

variable {k : Type u} [Field k] [CharZero k]
  {G : GroupScheme (Spec (CommRingCat.of k))} [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom]

omit [CharZero k] in
private theorem root_coroot_eigenvector (p : SplitPinning G) (a : p.rootIndex)
    (χ : characterLattice p.torus) {y : Additive (lieKernel G k)}
    (hy : y ∈ weightSpace p.inclusion χ) :
    ⁅cocharacterLieVector (CommGroupScheme.groupHom (p.rootDatum.coroot a) ≫ p.inclusion), y⁆ =
      (p.rootDatum.toLinearMap χ (p.rootDatum.coroot a) : k) • y := by
  let v := p.rootDatum.coroot a
  apply lie_cocharacterLieVector_of_mem_weightSpace
  rw [p.isRootDatum.1, latticePairing_apply, Gm.powerHom_gmEndEquiv]
  intro A _ _ t
  have h := hy A (t ≫ (CommGroupScheme.groupHom v).hom.hom)
  rw [← Lie.characterValue_comp] at h
  simpa only [Grp.comp_hom_hom, Category.assoc] using h

set_option maxHeartbeats 1200000 in
/-- A nonzero root vector for a split maximal torus with symmetric Cartan matrix is extremal. -/
theorem isExtremal_of_rootVector (p : SplitPinning G)
    (hsym : ∀ a b : p.base.support, p.rootDatum.pairing a.val b.val =
      p.rootDatum.pairing b.val a.val)
    (a : p.rootIndex) {x : Additive (lieKernel G k)} (hx0 : x ≠ 0)
    (hx : x ∈ weightSpace p.inclusion (p.rootDatum.root a)) : Langlands.Lie.IsExtremal k x := by
  classical
  let P := p.rootDatum
  have := p.isReduced
  have : Module.IsTorsionFree ℤ (characterLattice p.torus) :=
    (LinearMap.IsPerfPair.bijective_left P.toLinearMap).injective.moduleIsTorsionFree
      _ (fun r x => map_smul P.toLinearMap r x)
  let L := Additive (lieKernel G k)
  let H := cocharacterLieVector (CommGroupScheme.groupHom (P.coroot a) ≫ p.inclusion)
  let adH : Module.End k L := LieAlgebra.ad k L H
  let g : characterLattice p.torus → ℤ := fun χ => P.toLinearMap χ (P.coroot a)
  let W (n : ℤ) : Submodule k L :=
    ⨆ χ : {χ : characterLattice p.torus // g χ = n}, weightSpace p.inclusion χ.1
  have hS : ∀ i j, P.pairing i j = P.pairing j i :=
    rootDatum_pairing_symmetric_of_base P p.base (fun i hi j hj => hsym ⟨i, hi⟩ ⟨j, hj⟩)
  have hgrade (χ : characterLattice p.torus) (hχ : weightSpace p.inclusion χ ≠ ⊥) :
      -2 ≤ g χ ∧ g χ ≤ 2 := by
    by_cases hz : χ = 0
    · simp [g, hz]
    have hχr : χ ∈ Set.range P.root := p.isRootDatum.2.1.symm ▸ mem_roots.mpr ⟨hz, hχ⟩
    obtain ⟨i, rfl⟩ := hχr
    exact pairing_bound_of_symmetric P hS i a
  have hWtop : ⨆ n, W n = ⊤ := by
    refine eq_top_iff.mpr ?_
    rw [← (isInternal_weightSpace_of_isSplitTorus k G p.torus p.isSplitTorus
      p.inclusion).submodule_iSup_eq_top]
    exact iSup_le fun χ => le_iSup_of_le (g χ) (le_iSup_of_le ⟨χ, rfl⟩ le_rfl)
  have hWle (n : ℤ) : W n ≤ adH.eigenspace (n : k) := by
    refine iSup_le fun χ y hy => Module.End.mem_eigenspace_iff.mpr ?_
    have h := root_coroot_eigenvector p a χ.1 hy
    change ⁅H, y⁆ = (n : k) • y
    exact χ.2 ▸ h
  have hWeq (n : ℤ) : W n = adH.eigenspace (n : k) :=
    Langlands.Algebra.BaseChangeEigenvectors.eq_eigenspace_of_iSup_eq_top
      adH W (fun n : ℤ => (n : k)) Int.cast_injective
      (fun n y hy => Module.End.mem_eigenspace_iff.mp (hWle n hy)) hWtop n
  have hWout {n : ℤ} (hn : 2 < n) : W n = ⊥ := by
    refine eq_bot_iff.mpr (iSup_le fun χ => ?_)
    by_contra hne
    exact (not_le_of_gt hn) (χ.2 ▸ (hgrade χ (fun hb => hne hb.le)).2)
  have hWtwo : W 2 ≤ weightSpace p.inclusion (P.root a) := by
    refine iSup_le fun χ => ?_
    by_cases hχ : weightSpace p.inclusion χ.1 = ⊥
    · rw [hχ]
      exact bot_le
    have hχ0 : χ.1 ≠ 0 := by intro hz; simpa [g, hz] using χ.2
    have hχr : χ.1 ∈ Set.range P.root := p.isRootDatum.2.1.symm ▸ mem_roots.mpr ⟨hχ0, hχ⟩
    obtain ⟨i, hi⟩ := hχr
    have hia : P.pairing i a = 2 := by
      change g (P.root i) = 2
      rw [hi]
      exact χ.2
    have hia' := (P.pairing_two_two_iff i a).mp ⟨hia, (hS a i).trans hia⟩
    rw [← hi, hia']
  have hx2 : ⁅H, x⁆ = (2 : k) • x := by
    have h := root_coroot_eigenvector p a _ hx
    change ⁅H, x⁆ = (P.pairing a a : k) • x at h
    simpa only [P.pairing_same, Int.cast_ofNat] using h
  have hshift (n : ℤ) {y : L} (hy : ⁅H, y⁆ = (n : k) • y) :
      ⁅H, ⁅x, y⁆⁆ = ((n + 2 : ℤ) : k) • ⁅x, y⁆ := by
    rw [leibniz_lie, hx2, hy, smul_lie, lie_smul, ← add_smul, Int.cast_add, Int.cast_ofNat, add_comm]
  let d := (LieAlgebra.ad k L x).comp (LieAlgebra.ad k L x)
  have hline : ∀ y : L, d y ∈ weightSpace p.inclusion (P.root a) := by
    suffices hle : (⊤ : Submodule k L) ≤ (weightSpace p.inclusion (P.root a)).comap d from
      fun y => hle (Submodule.mem_top : y ∈ (⊤ : Submodule k L))
    rw [← (isInternal_weightSpace_of_isSplitTorus k G p.torus p.isSplitTorus
      p.inclusion).submodule_iSup_eq_top]
    refine iSup_le fun χ y hy => ?_
    change ⁅x, ⁅x, y⁆⁆ ∈ weightSpace p.inclusion (P.root a)
    by_cases hχ : weightSpace p.inclusion χ = ⊥
    · have hy0 : y = 0 := by simpa only [hχ, Submodule.mem_bot] using hy
      rw [hy0, lie_zero, lie_zero]
      exact Submodule.zero_mem _
    have hg := hgrade χ hχ
    have hy' : ⁅H, y⁆ = (g χ : k) • y := root_coroot_eigenvector p a χ hy
    have hdy : ⁅x, ⁅x, y⁆⁆ ∈ W (g χ + 2 + 2) := by
      rw [hWeq]
      exact Module.End.mem_eigenspace_iff.mpr (hshift _ (hshift _ hy'))
    rcases eq_or_lt_of_le (show 2 ≤ g χ + 2 + 2 by omega) with heq | hgt
    · rw [← heq] at hdy
      exact hWtwo hdy
    · rw [hWout hgt] at hdy
      rw [(Submodule.mem_bot k).mp hdy]
      exact Submodule.zero_mem _
  have haroot : P.root a ∈ roots p.inclusion := p.isRootDatum.2.1 ▸ Set.mem_range_self a
  obtain ⟨e⟩ := splitRootLieLine k G p.isConnectedReductive p.torus p.isSplitTorus p.inclusion
    p.isMaximalTorus (P.root a) haroot
  have hdim : Module.finrank k (weightSpace p.inclusion (P.root a)) = 1 := by
    simpa only [Module.finrank_self] using e.finrank_eq.symm
  have hspan := eq_span_singleton_of_mem_of_finrank_eq_one hdim hx hx0
  obtain ⟨c, hc⟩ := Module.Projective.exists_dual_eq_one k hx0
  refine ⟨c.comp d, fun y => ?_⟩
  obtain ⟨t, ht⟩ := Submodule.mem_span_singleton.mp (hspan ▸ hline y)
  change d y = c (d y) • x
  rw [← ht, map_smul, hc, smul_eq_mul, mul_one]

/-- For a split pinning whose simple-root pairing is symmetric, every nonzero root vector
has the extremal double-bracket property. -/
def SplitRootExtremalStatement : Prop :=
  ∀ (k : Type u) [Field k] [CharZero k] (G : GroupScheme (Spec (CommRingCat.of k)))
    [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom] (p : SplitPinning G),
    (∀ a b : p.base.support, p.rootDatum.pairing a.val b.val =
      p.rootDatum.pairing b.val a.val) →
    ∀ (a : p.rootIndex) (x : Additive (lieKernel G k)), x ≠ 0 →
      x ∈ weightSpace p.inclusion (p.rootDatum.root a) → Langlands.Lie.IsExtremal k x

theorem splitRootExtremal : SplitRootExtremalStatement.{u} := by
  intro k _ _ G _ _ p hsym a x hx0 hx
  exact isExtremal_of_rootVector p hsym a hx0 hx

/-- In Cartan type `E₈`, the symmetric-base hypothesis is automatic. -/
theorem isExtremal_of_typeE8_rootVector (p : SplitPinning G) (e : p.base.support ≃ Fin 8)
    (hE : ∀ a b : p.base.support, p.rootDatum.pairing a.val b.val = CartanMatrix.E 8 (e a) (e b))
    (a : p.rootIndex) {x : Additive (lieKernel G k)} (hx0 : x ≠ 0)
    (hx : x ∈ weightSpace p.inclusion (p.rootDatum.root a)) : Langlands.Lie.IsExtremal k x := by
  refine isExtremal_of_rootVector p ?_ a hx0 hx
  intro i j
  rw [hE, hE]
  exact congrFun (congrFun (CartanMatrix.E_transpose 8) (e j)) (e i)

end Langlands.GroupScheme.Lie
