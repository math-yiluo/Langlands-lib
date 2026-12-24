import Langlands.Endoscopy.Weighted.KostantCorrectionTransport
import Langlands.Endoscopy.Weighted.PinnedRoots
import Langlands.Ngo.ToralCentralizer
import Langlands.GroupScheme.Reductive.PinnedAutomorphismLift

/-! # Words of pinned simple lifts acting on the split torus -/

noncomputable section
universe u

open CategoryTheory AlgebraicGeometry Opposite Langlands.GroupScheme Langlands.Ngo
open Langlands.GroupScheme.LocalSplitCell Langlands.GroupScheme.LinkedRootParametrization
open scoped CategoryTheory.MonObj

namespace Langlands.Endoscopy.Weighted.PinnedWord

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
set_option maxRecDepth 4096

section Algebra
variable {R H : Type*} [CommRing R] [Group H] (A B : R → H) (D : Rˣ → H)
    (addA : ∀ x y, A (x+y) = A x * A y) (addB : ∀ x y, B (x+y) = B x * B y)
    (rel : ∀ x y (v : Rˣ), v.val = 1 + x*y →
      A x * B y = B ((v⁻¹).val * y) * D v * A ((v⁻¹).val * x))

include addA addB rel in
private theorem braid (v : Rˣ) (hv : v.val = 2) (na : ∀ x, A (-x) = (A x)⁻¹)
    (nb : ∀ x, B (-x) = (B x)⁻¹) :
    A 1 * B (-1) * A 1 = B (-1) * A 1 * B (-1) := by
  have hp := congrArg Inv.inv (rel 1 1 v (by rw [hv]; ring))
  have hm := congrArg Inv.inv (rel (-1) (-1) v (by rw [hv]; ring))
  simp only [mul_neg_one, mul_one, mul_inv_rev, ← na, ← nb, neg_neg] at hp hm
  have half : (v⁻¹).val + (v⁻¹).val = 1 := by
    rw [← mul_two, ← hv, Units.inv_mul]
  have key : A 1 * (B (-1) * A (-1)) = B 1 * A 1 * B (-1) := by
    rw [hp, hm, ← mul_assoc, ← addA, show 1 + -(v⁻¹).val = (v⁻¹).val by linear_combination -half,
      mul_assoc, mul_assoc, ← addB, show (v⁻¹).val + -1 = -(v⁻¹).val by linear_combination half]
  rw [na, ← mul_assoc, mul_inv_eq_iff_eq_mul] at key
  rw [nb 1] at key ⊢
  rw [mul_assoc (B 1)⁻¹]
  exact (show A 1 * (B 1)⁻¹ * A 1 = (B 1)⁻¹ * (B 1 * A 1 * (B 1)⁻¹ * A 1) by group).trans
    (congrArg ((B 1)⁻¹ * ·) key.symm)

end Algebra

variable {k : Type u} [Field k] {G : GroupScheme (Spec (CommRingCat.of k))}
  [IsAffineHom G.X.hom] {p : SplitPinning G} {c : p.base.support → ℤ}
  (r : KostantRootMaps p c)

private theorem gauss (a : p.base.support) (Z : Over (Spec (CommRingCat.of k)))
    (x y : Γ(Z.left, ⊤)) (v : Γ(Z.left, ⊤)ˣ) (hv : v.val = 1 + x*y) :
    rootPoint (r.pos a) Z x * rootPoint (r.neg a) Z y =
    rootPoint (r.neg a) Z ((v⁻¹).val * y) *
      cocharacterPointAt Z p.inclusion (p.rootDatum.coroot a) v *
      rootPoint (r.pos a) Z ((v⁻¹).val * x) := by
  let q := VectorGroup.scalarPoint (CommRingCat.of k) Z
  have h (b : Γ(Z.left, ⊤)) : RootCell.crd (q b) = b := by
    rw [RootCell.crd, VectorGroup.coordinates_scalarPoint]
  exact r.relation a Z (q x) (q y) (q ((v⁻¹).val * x)) (q ((v⁻¹).val * y)) v
    (by rwa [h, h]) (by rw [h, h]) (by rw [h, h])

/-- When `2` is invertible, the pinned lift `x_a(1) x_{-a}(-1) x_a(1)` is the
normalizing point of the rank-one Weyl element. -/
theorem simpleLift_eq (h2 : (2 : k) ≠ 0) (a : p.base.support) :
    r.simpleLift a = G.constantPoint (weylPoint (r.pos a) (r.neg a))
      ((algSpec (CommRingCat.of k)).obj (op (CommAlgCat.of k k))) := by
  let v := Units.map (secMap k).toMonoidHom (Units.mk0 2 h2)
  have hv : v.val = 2 := map_ofNat (secMap k) 2
  simp only [KostantRootMaps.simpleLift, simpleRootPoint, VectorGroup.affinePoint_eq_scalarPoint,
    map_neg, map_one, constantPoint_weylPoint]
  let Z := (algSpec (CommRingCat.of k)).obj (op (CommAlgCat.of k k))
  exact braid (rootPoint (r.pos a) Z) (rootPoint (r.neg a) Z)
    (cocharacterPointAt Z p.inclusion (p.rootDatum.coroot a))
    (rootPoint_add _ _) (rootPoint_add _ _) (gauss r a Z) v hv
    (rootPoint_neg _ _) (rootPoint_neg _ _)

theorem ofIdx_smul (a : p.base.support) (χ : characterLattice p.torus) :
    RootPairing.weylGroup.ofIdx p.rootDatum a • χ =
      (latticeReflectionIso (p.rootDatum.root a) (p.rootDatum.coroot a)
        (KostantTransition.pairing_two a)).inv ≫ χ := by
  rw [KostantTransition.reflected_character, latticeReflectionIso_inv]

theorem simple_mem (hw : IsUnit (Nat.card p.rootDatum.weylGroup : k)) (a : p.base.support) {χ : characterLattice p.torus}
    {X : Additive (lieKernel G k)} (hX : X ∈ weightSpace p.inclusion χ) :
    adjoint G k (r.simpleLift a) X ∈
      weightSpace p.inclusion (RootPairing.weylGroup.ofIdx p.rootDatum a • χ) := by
  rw [ofIdx_smul, simpleLift_eq r (PinnedOrbit.two_ne_zero hw a.val) a]
  exact (KostantTransition.normalizes r a).adjoint_mem_weightSpace hX

/-- A word of pinned simple lifts carries a weight space into the weight space
of the corresponding Weyl translate. -/
theorem word_mem (hw : IsUnit (Nat.card p.rootDatum.weylGroup : k)) (L : List p.base.support) {χ : characterLattice p.torus}
    {X : Additive (lieKernel G k)} (hX : X ∈ weightSpace p.inclusion χ) :
    adjoint G k (L.map r.simpleLift).prod X ∈ weightSpace p.inclusion (simpleWord p L • χ) := by
  induction L with
  | nil =>
    simpa only [List.map_nil, List.prod_nil, map_one, Module.End.one_apply, simpleWord,
      one_smul] using hX
  | cons a L ih =>
    rw [List.map_cons, List.prod_cons, map_mul, Module.End.mul_apply,
      show simpleWord p (a :: L) = RootPairing.weylGroup.ofIdx p.rootDatum a * simpleWord p L by
        simp [simpleWord], mul_smul]
    exact simple_mem r hw a ih

theorem simpleWord_cons (a : p.base.support) (L : List p.base.support) :
    simpleWord p (a :: L) = RootPairing.weylGroup.ofIdx p.rootDatum a * simpleWord p L := by
  simp [simpleWord]

/-- Reflecting a character and the point at which it is evaluated leaves the value fixed. -/
theorem characterValue_reflection {A : Type u} [CommRing A] [Algebra k A] (a : p.base.support)
    (χ : characterLattice p.torus) (t : Lie.AffinePoints p.torus.toGrp A) :
    Lie.characterValue (RootPairing.weylGroup.ofIdx p.rootDatum a • χ)
        (t ≫ (CommGroupScheme.groupHom (latticeReflectionIso (p.rootDatum.root a)
          (p.rootDatum.coroot a) (KostantTransition.pairing_two a)).hom).hom.hom) =
      Lie.characterValue χ t := by
  rw [ofIdx_smul, ← Lie.characterValue_comp, Iso.hom_inv_id_assoc]

/-- Conjugation by a word of pinned simple lifts moves torus points by the
corresponding Weyl element. -/
theorem word_conj (hw : IsUnit (Nat.card p.rootDatum.weylGroup : k)) (L : List p.base.support)
    (t : Lie.AffinePoints p.torus.toGrp k) :
    ∃ t' : Lie.AffinePoints p.torus.toGrp k,
      (L.map r.simpleLift).prod * (t ≫ p.inclusion.hom.hom) * (L.map r.simpleLift).prod⁻¹ =
        t' ≫ p.inclusion.hom.hom ∧
      ∀ χ : characterLattice p.torus,
        Lie.characterValue (simpleWord p L • χ) t' = Lie.characterValue χ t := by
  induction L with
  | nil => exact ⟨t, by simp, fun χ => by simp [simpleWord]⟩
  | cons a L ih =>
    obtain ⟨t₁, h₁, c₁⟩ := ih
    refine ⟨t₁ ≫ (CommGroupScheme.groupHom (latticeReflectionIso (p.rootDatum.root a)
      (p.rootDatum.coroot a) (KostantTransition.pairing_two a)).hom).hom.hom, ?_, fun χ => ?_⟩
    · rw [List.map_cons, List.prod_cons,
        show ∀ x y z : Lie.AffinePoints G k, x * y * z * (x * y)⁻¹ = x * (y * z * y⁻¹) * x⁻¹ by
          intro x y z; group, h₁, simpleLift_eq r (PinnedOrbit.two_ne_zero hw a.val) a]
      exact (KostantTransition.normalizes r a).conj_comp _ t₁
    · rw [simpleWord_cons, mul_smul, characterValue_reflection, c₁]

/-- A word of pinned simple lifts carries the toral summand to itself, moving
tangent vectors by the corresponding Weyl element. -/
theorem word_toral (hw : IsUnit (Nat.card p.rootDatum.weylGroup : k)) (L : List p.base.support)
    (ξ : lieKernel p.torus.toGrp k) :
    ∃ ξ' : lieKernel p.torus.toGrp k,
      adjoint G k (L.map r.simpleLift).prod (toralVector p ξ) = toralVector p ξ' ∧
      ∀ χ : characterLattice p.torus,
        Lie.characterValue (simpleWord p L • χ) ξ'.val = Lie.characterValue χ ξ.val := by
  induction L with
  | nil =>
    exact ⟨ξ, by simp, fun χ => by simp [simpleWord]⟩
  | cons a L ih =>
    obtain ⟨ξ₁, h₁, c₁⟩ := ih
    refine ⟨Lie.targetMap (CommGroupScheme.groupHom (latticeReflectionIso (p.rootDatum.root a)
      (p.rootDatum.coroot a) (KostantTransition.pairing_two a)).hom) k ξ₁, ?_, fun χ => ?_⟩
    · rw [List.map_cons, List.prod_cons, map_mul, Module.End.mul_apply, h₁,
        CameralValues.toralVector_targetMap (KostantTransition.normalizes r a) ξ₁,
        simpleLift_eq r (PinnedOrbit.two_ne_zero hw a.val) a]
    · rw [simpleWord_cons, mul_smul]
      exact (characterValue_reflection a _ ξ₁.val).trans (c₁ χ)

/-- A based automorphism of the root datum carries the action of a simple word
to the action of the permuted simple word. -/
theorem weightEquiv_simpleWord (e : RootPairing.Aut p.rootDatum)
    (he : e ∈ p.basedRootDatumAut) (L : List p.base.support) (χ : characterLattice p.torus) :
    e.weightEquiv (simpleWord p L • χ) =
      simpleWord p (L.map (e.indexEquiv.subtypeEquiv he)) • e.weightEquiv χ := by
  induction L with
  | nil => simp [simpleWord]
  | cons a L ih =>
    rw [List.map_cons, simpleWord_cons, simpleWord_cons, mul_smul, mul_smul, ← ih]
    exact RootPairing.Equiv.weightEquiv_reflection _ _ _

/-- A nonzero vector lies in at most one weight space. -/
theorem eq_of_mem_weightSpace [LocallyOfFiniteType G.X.hom] {χ χ' : characterLattice p.torus}
    {X : Additive (lieKernel G k)} (hX : X ≠ 0) (h : X ∈ weightSpace p.inclusion χ)
    (h' : X ∈ weightSpace p.inclusion χ') : χ = χ' := by
  classical
  by_contra hne
  have hd := (DirectSum.IsInternal.submodule_iSupIndep
    (isInternal_weightSpace_of_isSplitTorus k G p.torus p.isSplitTorus
      p.inclusion)).pairwiseDisjoint hne
  exact hX (Submodule.disjoint_def.mp hd X h h')

end Langlands.Endoscopy.Weighted.PinnedWord
