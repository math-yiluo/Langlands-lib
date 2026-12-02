import Langlands.Covering.BrylinskiDeligne.ChevalleySteinbergProjection
import Langlands.Covering.BrylinskiDeligne.SteinbergCharacterAction
import Langlands.GroupScheme.Rational.OrthogonalOrbitRootCoordinates

/-! # The pinned torus action on the Steinberg group

The roots label the integral Chevalley commutator terms. Evaluating them on a point
of the pinned torus gives a character of the Steinberg presentation. The resulting
scaling of the generators projects to conjugation by the torus point.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Covering.BrylinskiDeligne

open Langlands.GroupScheme Langlands.GroupScheme.SplitExistence
open Langlands.GroupTheory

section RootLabelling

variable {J X Y : Type u} [AddCommGroup X] [AddCommGroup Y] {P : RootDatum J X Y}
  {b : P.Base} [Finite J] [P.IsReduced] (D : ChevalleyLieData P b) (r : SteinbergRank)

/-- In either rank branch, a signed commutator term of bidegree `(i,j)` has root
`iα + jβ`. -/
theorem chevalleySteinbergData_commutatorTerm_root {α β : J}
    (h : β ≠ (chevalleySteinbergData D r).opposite α) {term : SteinbergCommTerm J}
    (hterm : term ∈ (chevalleySteinbergData D r).commutatorTerms α β h) :
    P.root term.root =
      (term.leftExponent : ℕ) • P.root α + (term.rightExponent : ℕ) • P.root β := by
  change term ∈ (D.rescaledCommutatorTerms α β (root_ne_neg_root_of_ne_negIndex h)
    D.toChevalleyData.steinbergSign).map chevalleySteinbergCommTerm at hterm
  obtain ⟨q, _, rfl⟩ := List.mem_map.mp hterm
  exact q.root_eq

/-- In the signed Chevalley coordinates, the opposite index has root `−α` and each
commutator term of bidegree `(i,j)` has root `iα + jβ`. -/
theorem chevalleySteinbergData_isRootLabelling :
    (chevalleySteinbergData D r).IsRootLabelling P.root := by
  constructor
  · intro α
    rw [chevalleySteinbergData_opposite, negIndex_apply, RootPairing.root_reflectionPerm,
      RootPairing.reflection_apply_self]
  · intro _ α β h term hterm
    exact chevalleySteinbergData_commutatorTerm_root D r h hterm

end RootLabelling

section Pinning

set_option backward.isDefEq.respectTransparency false

variable {k : Type u} [Field k] {G : GroupScheme (Spec (CommRingCat.of k))}
  [IsAffineHom G.X.hom] (p : SplitPinning G)

local instance : p.rootDatum.IsReduced := p.isReduced

variable {D : ChevalleyLieData p.rootDatum p.base}

/-- A torus point gives a compatible family of root scalars by evaluating the roots
of the pinning on that point. -/
def pinnedTorusRootCharacters (r : SteinbergRank) :
    rationalPoints p.torus.toGrp →* (chevalleySteinbergData D r).rootCharacters k where
  toFun t := (chevalleySteinbergData D r).labelledCharacter
    (chevalleySteinbergData_isRootLabelling D r)
    ((MonoidHom.eval t).toAdditive.comp (rationalCharacterEvalHom.comp
      (rationalCharacters.equivCharacterLattice p.torus).symm.toAddMonoidHom))
  map_one' := Subtype.ext (funext fun a =>
    (rationalCharacterEval ((rationalCharacters.equivCharacterLattice p.torus).symm
      (p.rootDatum.root a))).map_one)
  map_mul' t s := Subtype.ext (funext fun a =>
    (rationalCharacterEval ((rationalCharacters.equivCharacterLattice p.torus).symm
      (p.rootDatum.root a))).map_mul t s)

@[simp]
theorem pinnedTorusRootCharacters_apply (r : SteinbergRank)
    (t : rationalPoints p.torus.toGrp) (a : p.rootIndex) :
    (pinnedTorusRootCharacters p (D := D) r t : p.rootIndex → kˣ) a =
      rationalCharacterEval ((rationalCharacters.equivCharacterLattice p.torus).symm
        (p.rootDatum.root a)) t :=
  rfl

/-- The pinned torus acts on the Steinberg group by multiplying each root parameter
by the value of its root character. -/
def pinnedSteinbergTorusAction (r : SteinbergRank) :
    rationalPoints p.torus.toGrp →* MulAut (SteinbergGroup k (chevalleySteinbergData D r)) :=
  (SteinbergGroup.characterAction _).comp (pinnedTorusRootCharacters p r)

/-- The same torus action on the quotient imposing multiplicativity of the torus words. -/
def pinnedTorusDefectTorusAction (r : SteinbergRank) :
    rationalPoints p.torus.toGrp →* MulAut (TorusDefectQuotient k (chevalleySteinbergData D r)) :=
  (TorusDefectQuotient.characterAction _).comp (pinnedTorusRootCharacters p r)

variable (M : D.toChevalleyData.ChevGroup k)

/-- Conjugation of a signed root point by a rational torus point scales the parameter
by its root character. -/
theorem pinnedSteinbergRoot_conj (t : rationalPoints p.torus.toGrp) (a : p.rootIndex) (s : k) :
    MulAut.conj (rationalPoints.map p.inclusion t) (pinnedSteinbergRoot p M a s) =
      pinnedSteinbergRoot p M a
        ((rationalCharacterEval ((rationalCharacters.equivCharacterLattice p.torus).symm
          (p.rootDatum.root a)) t : k) * s) := by
  let ε : k := ((D.toChevalleyData.steinbergSign a : ℤ) : k)
  have h := (p.chevalleyRootParametrization M a).torus_equivariant
    (Over.mk (𝟙 (Spec (CommRingCat.of k)))) t
    (LinkedRootParametrization.secMap k (ε * s))
  rw [LinkedRootParametrization.charValue_base,
    ← map_mul (LinkedRootParametrization.secMap k) _ (ε * s)] at h
  simp only [MulAut.conj_apply, pinnedSteinbergRoot_eq_rationalPoint, rationalPoints.map_apply,
    SplitPinning.RootParametrization.rationalPoint, SplitPinning.RootParametrization.point]
  rw [mul_left_comm ε]
  exact h

/-- The Steinberg projection intertwines the action of the torus with conjugation
on the actual rational points. -/
theorem pinnedSteinbergProjection_torusAction (r : SteinbergRank)
    (t : rationalPoints p.torus.toGrp) (g : SteinbergGroup k (chevalleySteinbergData D r)) :
    pinnedSteinbergProjection p M r (pinnedSteinbergTorusAction p r t g) =
      MulAut.conj (rationalPoints.map p.inclusion t) (pinnedSteinbergProjection p M r g) := by
  let π := pinnedSteinbergProjection p M r
  have h : π.comp (pinnedSteinbergTorusAction p r t).toMonoidHom =
      (MulAut.conj (rationalPoints.map p.inclusion t)).toMonoidHom.comp π := by
    refine SteinbergGroup.hom_ext _ fun a s => ?_
    simp only [π, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, pinnedSteinbergTorusAction,
      SteinbergGroup.characterAction_rootGenerator, pinnedTorusRootCharacters_apply,
      pinnedSteinbergProjection_rootGenerator]
    exact (pinnedSteinbergRoot_conj p M t a s).symm
  exact DFunLike.congr_fun h g

/-- The projection from the torus-defect quotient also intertwines the torus
action with conjugation. -/
theorem pinnedTorusDefectProjection_torusAction (r : SteinbergRank)
    (t : rationalPoints p.torus.toGrp) (g : TorusDefectQuotient k (chevalleySteinbergData D r)) :
    pinnedTorusDefectProjection p M r (pinnedTorusDefectTorusAction p r t g) =
      MulAut.conj (rationalPoints.map p.inclusion t) (pinnedTorusDefectProjection p M r g) := by
  let π := pinnedTorusDefectProjection p M r
  have h : π.comp (pinnedTorusDefectTorusAction p r t).toMonoidHom =
      (MulAut.conj (rationalPoints.map p.inclusion t)).toMonoidHom.comp π := by
    refine TorusDefectQuotient.hom_ext _ fun a s => ?_
    simp only [π, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, pinnedTorusDefectTorusAction,
      TorusDefectQuotient.characterAction_rootGenerator, pinnedTorusRootCharacters_apply,
      pinnedTorusDefectProjection_rootGenerator]
    exact (pinnedSteinbergRoot_conj p M t a s).symm
  exact DFunLike.congr_fun h g

/-- When the pinned projection is a universal central extension, the torus action
agrees with the unique lift of conjugation. -/
theorem pinnedSteinbergTorusAction_eq_liftAut (r : SteinbergRank)
    (h : IsUniversalCentralExtension.{u} (pinnedSteinbergProjection p M r))
    (t : rationalPoints p.torus.toGrp) :
    pinnedSteinbergTorusAction p (D := D) r t =
      h.liftAut (MulAut.conj (rationalPoints.map p.inclusion t)) := by
  refine h.liftAut_unique _ _ (pinnedSteinbergProjection_torusAction p M r t)

end Pinning

end Langlands.Covering.BrylinskiDeligne
