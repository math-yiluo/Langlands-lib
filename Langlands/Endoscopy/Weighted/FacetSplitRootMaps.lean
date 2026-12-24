import Langlands.Endoscopy.Weighted.FacetPinnedWeightProof
import Langlands.Endoscopy.Weighted.FacetInitialExpansionProof
import Langlands.Endoscopy.Weighted.FacetWordIntegrality
import Langlands.GroupScheme.Rational.NegativeRootPartner

/-! # Root maps of a normalized simple-root family in every characteristic

A family of normalized simple-root parametrizations of a split pinning, each
completed by its linked negative partner, is a family of Kostant root maps with
all coefficients equal to one. The positive-negative-positive word of each pair
normalizes the torus through the simple reflection, so the simple lifts move
weight spaces of the Lie algebra by the simple reflections. None of this needs a
condition on the characteristic. -/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry Opposite Langlands.GroupScheme Langlands.Ngo
open Langlands.GroupScheme.LocalSplitCell Langlands.GroupScheme.LinkedRootParametrization
open scoped CategoryTheory.MonObj MonoidalCategory

namespace Langlands.Endoscopy.Weighted

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000
set_option maxRecDepth 12000

variable {k : Type u} [Field k] {G : GroupScheme (Spec (CommRingCat.of k))}
  [IsAffineHom G.X.hom] {p : SplitPinning G}

namespace KostantRootMaps

/-- A normalized parametrization of every simple root, with the linked negative
partner of each, gives Kostant root maps with unit coefficients. -/
def ofNormalized (x : ∀ a : p.base.support, p.NormalizedRootParametrization a) :
    KostantRootMaps p (fun _ => 1) where
  pos a := (x a).hom
  neg a := (x a).linked.negative
  pos_weight a := (x a).torus_equivariant
  neg_weight a := (x a).linked.negative_equivariant
  relation a Z := by
    have h := (x a).linked.relation Z
    rw [(x a).linked_positive] at h
    exact h
  tangent a := by
    rw [Int.cast_one, one_smul]
    have h := (x a).derivative
    rw [← Facet.gaEpsilon_eq_standardEpsilon] at h
    exact h

@[simp] theorem ofNormalized_pos (x : ∀ a : p.base.support, p.NormalizedRootParametrization a)
    (a : p.base.support) : (ofNormalized x).pos a = (x a).hom := rfl

@[simp] theorem ofNormalized_neg (x : ∀ a : p.base.support, p.NormalizedRootParametrization a)
    (a : p.base.support) : (ofNormalized x).neg a = (x a).linked.negative := rfl

variable {c : p.base.support → ℤ} (r : KostantRootMaps p c) (a : p.base.support)

/-- The positive-negative-positive word of the pair of root maps at a simple
root, as a point of `G` over the base. -/
def wordPoint : 𝟙_ (Over (Spec (CommRingCat.of k))) ⟶ G.X :=
  rootPoint (r.pos a) _ 1 * rootPoint (r.neg a) _ (-1) * rootPoint (r.pos a) _ 1

/-- The word point pulled back to a test scheme is the word of the pulled-back
root points. -/
theorem constantPoint_wordPoint (Z : Over (Spec (CommRingCat.of k))) :
    G.constantPoint (r.wordPoint a) Z =
      rootPoint (r.pos a) Z 1 * rootPoint (r.neg a) Z (-1) * rootPoint (r.pos a) Z 1 := by
  rw [← toUnit_comp_eq_constantPoint, wordPoint, MonObj.comp_mul, MonObj.comp_mul]
  simp only [comp_rootPoint, map_neg, map_one]

/-- The word point normalizes the torus through the simple reflection, in every
characteristic. -/
theorem wordPoint_normalizes : IsNormalizingPoint p.inclusion (r.wordPoint a)
    (latticeReflectionIso (p.rootDatum.root a) (p.rootDatum.coroot a)
      (KostantTransition.pairing_two a)) := by
  apply Grp.hom_ext
  have h := Facet.rootWord_conjugates r a _ (𝟙 _)
  dsimp only at h
  rw [← constantPoint_wordPoint, Category.id_comp, Category.id_comp,
    ← GroupScheme.comp_innerIso_hom] at h
  exact h

/-- The simple lift is the word point evaluated on the base. -/
theorem simpleLift_eq_wordPoint :
    r.simpleLift a = G.constantPoint (r.wordPoint a)
      ((algSpec (CommRingCat.of k)).obj (op (CommAlgCat.of k k))) := by
  rw [constantPoint_wordPoint]
  simp only [KostantRootMaps.simpleLift, simpleRootPoint, rootPoint,
    VectorGroup.affinePoint_eq_scalarPoint, map_neg, map_one]

/-- A simple lift carries a weight space to the weight space of the reflected
character, in every characteristic. -/
theorem simpleLift_mem_weightSpace {χ : characterLattice p.torus}
    {X : Additive (lieKernel G k)} (hX : X ∈ weightSpace p.inclusion χ) :
    adjoint G k (r.simpleLift a) X ∈ weightSpace p.inclusion (p.rootDatum.reflection a χ) := by
  have h := (r.wordPoint_normalizes a).adjoint_mem_weightSpace hX
  have he : p.rootDatum.reflection a χ = (latticeReflectionIso (p.rootDatum.root a)
      (p.rootDatum.coroot a) (KostantTransition.pairing_two a)).inv ≫ χ := by
    change _ = characterAut (latticeReflectionIso _ _ _) χ
    rw [characterAut_latticeReflectionIso, ← p.isRootDatum.1, RootPairing.reflection_apply]
    rfl
  rw [simpleLift_eq_wordPoint r a, he]
  exact h

/-- A word of simple lifts, with letters indexed through a map to the simple
roots, carries a weight space to the weight space of the character moved by the
corresponding product of simple reflections, in every characteristic. -/
theorem simpleWord_mem_weightSpace {β : Type*} (f : β → p.base.support)
    (l : List β) {χ : characterLattice p.torus} {X : Additive (lieKernel G k)}
    (hX : X ∈ weightSpace p.inclusion χ) :
    adjoint G k (l.map fun j => r.simpleLift (f j)).prod X ∈ weightSpace p.inclusion
      ((l.map fun j => p.rootDatum.reflection (f j).val).prod χ) := by
  induction l with
  | nil => simpa using hX
  | cons s l ih =>
    simp only [List.map_cons, List.prod_cons]
    rw [map_mul, Module.End.mul_apply, LinearEquiv.mul_apply]
    exact r.simpleLift_mem_weightSpace (f s) ih

end KostantRootMaps

end Langlands.Endoscopy.Weighted
