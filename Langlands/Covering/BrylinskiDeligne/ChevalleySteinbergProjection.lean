import Langlands.Covering.BrylinskiDeligne.SteinbergPresentation
import Langlands.GroupScheme.SplitExistence.SteinbergPoints
import Langlands.GroupScheme.SplitExistence.RootPointCommutator
import Langlands.GroupScheme.SplitExistence.PinnedChevalleyRootCoordinates

/-!
# The Steinberg projection on the points of a Chevalley group and of a pinned split group

Integral Chevalley data on a finite reduced based root datum give Steinberg presentation data:
the opposite of a root index is its negative, and the ordered commutator terms are the
integral Chevalley commutator coefficients rescaled to the signed root coordinates. The signed
root points of a Chevalley group over a field satisfy the Steinberg relations in both rank
branches and the torus relations, so evaluation on generators gives homomorphisms from the
Steinberg group and from its torus-defect quotient to the rational points. Composing with the
pinned isomorphism from a Chevalley model to a supplied split pinning gives the projection to
the rational points of the supplied group. Simple root generators go to the points of the
normalized simple root maps of the pinning and torus words go to the coroot points.

Steinberg, *Lectures on Chevalley Groups* (AMS, 2016), Chapter 3, Lemma 15 and Lemma 19, and
Chapter 6, Theorem 8.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj commutatorElement

namespace Langlands.Covering.BrylinskiDeligne

open Langlands.GroupScheme Langlands.GroupScheme.SplitExistence

section Data

variable {J X Y : Type u} [AddCommGroup X] [AddCommGroup Y] {P : RootDatum J X Y}
  {b : P.Base}

/-- A root index different from the negative of `α` has root different from `-α`. -/
theorem root_ne_neg_root_of_ne_negIndex {α β : J} (h : β ≠ negIndex P α) :
    P.root α ≠ -P.root β := by
  intro hab
  apply h
  apply P.root.injective
  rw [negIndex_apply, RootPairing.root_reflectionPerm, RootPairing.reflection_apply_self, hab,
    neg_neg]

/-- An integral commutator term as a term of the Steinberg presentation. -/
def chevalleySteinbergCommTerm {α β : J} (q : CommutatorTerm P α β) : SteinbergCommTerm J where
  root := q.root
  leftExponent := ⟨q.i, q.i_pos⟩
  rightExponent := ⟨q.j, q.j_pos⟩
  coefficient := q.coefficient

theorem chevalleySteinbergCommTerm_parameter {α β : J} (q : CommutatorTerm P α β) {F : Type*}
    [Field F] (t u : F) : (chevalleySteinbergCommTerm q).parameter t u = q.parameter t u :=
  rfl

variable (D : ChevalleyLieData P b) [Finite J] [P.IsReduced]

/-- The Steinberg presentation data of integral Chevalley data in a chosen rank branch: the
opposite of a root index is its negative, and the ordered commutator terms are the integral
Chevalley terms in the coordinates rescaled by `steinbergSign`. -/
def chevalleySteinbergData (r : SteinbergRank) : SteinbergPresentationData J where
  rank := r
  opposite := negIndex P
  opposite_involutive := negIndex_negIndex P
  commutatorTerms α β h :=
    (D.rescaledCommutatorTerms α β (root_ne_neg_root_of_ne_negIndex h)
      D.toChevalleyData.steinbergSign).map chevalleySteinbergCommTerm

@[simp]
theorem chevalleySteinbergData_rank (r : SteinbergRank) :
    (chevalleySteinbergData D r).rank = r :=
  rfl

@[simp]
theorem chevalleySteinbergData_opposite (r : SteinbergRank) (α : J) :
    (chevalleySteinbergData D r).opposite α = negIndex P α :=
  rfl

end Data

section ChevalleyPoints

variable {J X Y : Type u} [AddCommGroup X] [AddCommGroup Y] {P : RootDatum J X Y}
  {b : P.Base} (D : ChevalleyLieData P b) [Finite J] [P.IsReduced]
  {k : Type u} [Field k] (M : D.toChevalleyData.ChevGroup k)

/-- The Weyl words of the signed root points are the Chevalley Weyl points. -/
theorem chevalleySteinbergData_weylWord (r : SteinbergRank) (α : J) (a : kˣ) :
    (chevalleySteinbergData D r).weylWord (fun j t ↦ M.steinbergX j t) α a =
      M.steinbergW α a := by
  simp only [SteinbergPresentationData.weylWord, chevalleySteinbergData_opposite,
    ChevalleyData.ChevGroup.steinbergW, Units.val_inv_eq_inv_val]

/-- The torus words of the signed root points are the coroot points. -/
theorem chevalleySteinbergData_torusWord (r : SteinbergRank) (α : J) (a : kˣ) :
    (chevalleySteinbergData D r).torusWord (fun j t ↦ M.steinbergX j t) α a =
      M.corootPt α a := by
  rw [SteinbergPresentationData.torusWord, chevalleySteinbergData_weylWord,
    chevalleySteinbergData_weylWord, ← ChevalleyData.ChevGroup.steinbergH,
    ChevalleyData.ChevGroup.steinbergH_eq_corootPt]

/-- The signed root points satisfy the ordered commutator relations (B). -/
theorem chevalleySteinbergData_commutator (r : SteinbergRank) (α β : J)
    (h : β ≠ (chevalleySteinbergData D r).opposite α) (t u : k) :
    ⁅M.steinbergX α t, M.steinbergX β u⁆ =
      (chevalleySteinbergData D r).commutatorProduct (fun j s ↦ M.steinbergX j s) α β h t u := by
  have key := D.rescaledRootPt_commutator M α β (root_ne_neg_root_of_ne_negIndex h)
    D.toChevalleyData.steinbergSign t u
  simp only [SteinbergPresentationData.commutatorProduct, chevalleySteinbergData, List.map_map,
    Function.comp_def, chevalleySteinbergCommTerm_parameter]
  exact key

/-- The signed root points satisfy the rank-one Weyl conjugation relations (B′). -/
theorem chevalleySteinbergData_rankOne (r : SteinbergRank) (α : J) (a : kˣ) (u : k) :
    (chevalleySteinbergData D r).weylWord (fun j t ↦ M.steinbergX j t) α a *
        M.steinbergX α u *
        (chevalleySteinbergData D r).weylWord (fun j t ↦ M.steinbergX j t) α (-a) =
      M.steinbergX ((chevalleySteinbergData D r).opposite α) (-((a : k) ^ (-2 : ℤ)) * u) := by
  rw [chevalleySteinbergData_weylWord, chevalleySteinbergData_weylWord,
    ChevalleyData.ChevGroup.steinbergW_conj, chevalleySteinbergData_opposite,
    Units.val_inv_eq_inv_val, zpow_neg, zpow_ofNat, inv_pow]

/-- The signed root points satisfy the Steinberg relations in either rank branch. -/
theorem chevalleySteinbergData_satisfiesSteinbergRelations (r : SteinbergRank) :
    (chevalleySteinbergData D r).SatisfiesSteinbergRelations
      (fun j t ↦ M.steinbergX j t) := by
  refine ⟨fun α s t ↦ (M.steinbergX_add α s t).symm, ?_⟩
  cases r with
  | one => exact fun α a u ↦ chevalleySteinbergData_rankOne D M .one α a u
  | atLeastTwo => exact fun α β h t u ↦ chevalleySteinbergData_commutator D M .atLeastTwo α β h t u

/-- The signed root points satisfy the torus relations (C). -/
theorem chevalleySteinbergData_satisfiesTorusRelations (r : SteinbergRank) :
    (chevalleySteinbergData D r).SatisfiesTorusRelations (fun j t ↦ M.steinbergX j t) := by
  intro α a c
  simp only [chevalleySteinbergData_torusWord, ChevalleyData.ChevGroup.corootPt_mul]

/-- The projection from the Steinberg group to the rational points of a Chevalley group,
sending each root generator to the signed root point. -/
def chevalleySteinbergProjection (r : SteinbergRank) :
    SteinbergGroup k (chevalleySteinbergData D r) →* rationalPoints M.H :=
  SteinbergGroup.evaluate _ (fun j t ↦ M.steinbergX j t)
    (chevalleySteinbergData_satisfiesSteinbergRelations D M r)

/-- The projection from the torus-defect quotient to the rational points of a Chevalley
group. -/
def chevalleyTorusDefectProjection (r : SteinbergRank) :
    TorusDefectQuotient k (chevalleySteinbergData D r) →* rationalPoints M.H :=
  TorusDefectQuotient.evaluate _ (fun j t ↦ M.steinbergX j t)
    (chevalleySteinbergData_satisfiesSteinbergRelations D M r)
    (chevalleySteinbergData_satisfiesTorusRelations D M r)

@[simp]
theorem chevalleySteinbergProjection_rootGenerator (r : SteinbergRank) (α : J) (t : k) :
    chevalleySteinbergProjection D M r (SteinbergGroup.rootGenerator _ α t) =
      M.steinbergX α t :=
  SteinbergGroup.evaluate_rootGenerator _ _ _ α t

@[simp]
theorem chevalleyTorusDefectProjection_rootGenerator (r : SteinbergRank) (α : J) (t : k) :
    chevalleyTorusDefectProjection D M r (TorusDefectQuotient.rootGenerator _ α t) =
      M.steinbergX α t :=
  TorusDefectQuotient.evaluate_rootGenerator _ _ _ _ α t

/-- The Steinberg projection sends a torus word to the corresponding coroot point. -/
theorem chevalleySteinbergProjection_torusWord (r : SteinbergRank) (α : J) (a : kˣ) :
    chevalleySteinbergProjection D M r (SteinbergGroup.torusWord _ α a) = M.corootPt α a := by
  rw [SteinbergGroup.torusWord, SteinbergPresentationData.map_torusWord]
  simp only [chevalleySteinbergProjection_rootGenerator]
  exact chevalleySteinbergData_torusWord D M r α a

/-- The projection from the torus-defect quotient sends a torus word to the corresponding
coroot point. -/
theorem chevalleyTorusDefectProjection_torusWord (r : SteinbergRank) (α : J) (a : kˣ) :
    chevalleyTorusDefectProjection D M r (TorusDefectQuotient.torusWord _ α a) =
      M.corootPt α a := by
  rw [TorusDefectQuotient.torusWord, SteinbergPresentationData.map_torusWord]
  simp only [chevalleyTorusDefectProjection_rootGenerator]
  exact chevalleySteinbergData_torusWord D M r α a

/-- The projection factors through the torus-defect quotient. -/
theorem chevalleyTorusDefectProjection_comp (r : SteinbergRank) :
    (chevalleyTorusDefectProjection D M r).comp (SteinbergGroup.toTorusDefectQuotient _) =
      chevalleySteinbergProjection D M r :=
  SteinbergGroup.evaluate_comp_toTorusDefectQuotient _ _ _ _

end ChevalleyPoints

section Pinning

set_option backward.isDefEq.respectTransparency false

variable {k : Type u} [Field k] {G : GroupScheme (Spec (CommRingCat.of k))}
  [IsAffineHom G.X.hom] (p : SplitPinning G)

local instance : Module.Finite ℤ (characterLattice p.torus) :=
  (TorusSurjectionIsogenySection.characterLattice_free_finite p.isSplitTorus).2

local instance : Module.Free ℤ (characterLattice p.torus) :=
  (TorusSurjectionIsogenySection.characterLattice_free_finite p.isSplitTorus).1

local instance : p.rootDatum.IsReduced := p.isReduced

variable {D : ChevalleyLieData p.rootDatum p.base} (M : D.toChevalleyData.ChevGroup k)

local instance : IsAffineHom M.H.X.hom := M.affine
local instance : IsAffine M.H.X.left := isAffine_of_isAffineHom M.H.X.hom
local instance : Smooth M.H.X.hom := M.smooth

/-- The signed root point of the supplied group: the image of the signed Chevalley root point
under the pinned isomorphism from the Chevalley model. -/
def pinnedSteinbergRoot (a : p.rootIndex) (t : k) : rationalPoints G :=
  rationalPoints.map (p.chevalleyIso M).groupIso.hom (M.steinbergX a t)

theorem pinnedSteinbergRoot_add (a : p.rootIndex) (s t : k) :
    pinnedSteinbergRoot p M a (s + t) = pinnedSteinbergRoot p M a s * pinnedSteinbergRoot p M a t := by
  simp only [pinnedSteinbergRoot, ChevalleyData.ChevGroup.steinbergX_add, map_mul]

/-- The signed root point is the transported Chevalley root map evaluated at the parameter
multiplied by the integral sign of the root. -/
theorem pinnedSteinbergRoot_eq_rationalPoint (a : p.rootIndex) (t : k) :
    pinnedSteinbergRoot p M a t =
      (p.chevalleyRootParametrization M a).rationalPoint
        (((D.toChevalleyData.steinbergSign a : ℤ) : k) * t) := by
  rw [SplitPinning.chevalleyRootParametrization_rationalPoint,
    SplitPinning.chevalleyRootCoordEquiv_apply]
  rfl

/-- On a simple root the signed root point is the point of the normalized root map of the
pinning. -/
theorem pinnedSteinbergRoot_simple (a : p.base.support) (x : p.NormalizedRootParametrization a)
    (t : k) :
    pinnedSteinbergRoot p M a t = x.toRootParametrization.rationalPoint t := by
  have hsign : D.toChevalleyData.steinbergSign (a : p.rootIndex) = 1 :=
    D.toChevalleyData.steinbergSign_simple a
  have hhom := p.chevalleyRootParametrization_eq_normalized M a x
  rw [pinnedSteinbergRoot_eq_rationalPoint, hsign, Units.val_one, Int.cast_one, one_mul]
  simp only [SplitPinning.RootParametrization.rationalPoint, SplitPinning.RootParametrization.point,
    hhom]
  rfl

/-- The projection from the Steinberg group to the rational points of the supplied split
group. -/
def pinnedSteinbergProjection (r : SteinbergRank) :
    SteinbergGroup k (chevalleySteinbergData D r) →* rationalPoints G :=
  (rationalPoints.map (p.chevalleyIso M).groupIso.hom).comp (chevalleySteinbergProjection D M r)

/-- The projection from the torus-defect quotient to the rational points of the supplied split
group. -/
def pinnedTorusDefectProjection (r : SteinbergRank) :
    TorusDefectQuotient k (chevalleySteinbergData D r) →* rationalPoints G :=
  (rationalPoints.map (p.chevalleyIso M).groupIso.hom).comp
    (chevalleyTorusDefectProjection D M r)

@[simp]
theorem pinnedSteinbergProjection_rootGenerator (r : SteinbergRank) (a : p.rootIndex) (t : k) :
    pinnedSteinbergProjection p M r (SteinbergGroup.rootGenerator _ a t) =
      pinnedSteinbergRoot p M a t := by
  simp only [pinnedSteinbergProjection, MonoidHom.comp_apply,
    chevalleySteinbergProjection_rootGenerator, pinnedSteinbergRoot]

@[simp]
theorem pinnedTorusDefectProjection_rootGenerator (r : SteinbergRank) (a : p.rootIndex)
    (t : k) :
    pinnedTorusDefectProjection p M r (TorusDefectQuotient.rootGenerator _ a t) =
      pinnedSteinbergRoot p M a t := by
  simp only [pinnedTorusDefectProjection, MonoidHom.comp_apply,
    chevalleyTorusDefectProjection_rootGenerator, pinnedSteinbergRoot]

/-- The projection factors through the torus-defect quotient. -/
theorem pinnedTorusDefectProjection_comp (r : SteinbergRank) :
    (pinnedTorusDefectProjection p M r).comp (SteinbergGroup.toTorusDefectQuotient _) =
      pinnedSteinbergProjection p M r := by
  rw [pinnedTorusDefectProjection, MonoidHom.comp_assoc, chevalleyTorusDefectProjection_comp,
    pinnedSteinbergProjection]

/-- The pinned isomorphism carries the coroot point of the Chevalley model to the actual
coroot of the pinning evaluated at the unit. -/
theorem chevalleyIso_map_corootPt (a : p.rootIndex) (c : kˣ) :
    rationalPoints.map (p.chevalleyIso M).groupIso.hom (M.corootPt a c) =
      (Gm.affinePointsEquiv (𝟙 (Spec (CommRingCat.of k)))).symm c ≫ (p.corootHom a).hom.hom := by
  rw [← p.chevalleyIso_coroot_apply M a, rationalPoints.map_apply,
    ChevalleyData.ChevGroup.corootPt_eq_eval]
  rfl

/-- A torus word goes to the actual coroot of the pinning evaluated at the unit. -/
theorem pinnedSteinbergProjection_torusWord (r : SteinbergRank) (a : p.rootIndex) (c : kˣ) :
    pinnedSteinbergProjection p M r (SteinbergGroup.torusWord _ a c) =
      (Gm.affinePointsEquiv (𝟙 (Spec (CommRingCat.of k)))).symm c ≫ (p.corootHom a).hom.hom := by
  rw [pinnedSteinbergProjection, MonoidHom.comp_apply, chevalleySteinbergProjection_torusWord,
    chevalleyIso_map_corootPt]

/-- On the torus-defect quotient, a torus word also goes to the actual coroot of the pinning
evaluated at the unit. -/
theorem pinnedTorusDefectProjection_torusWord (r : SteinbergRank) (a : p.rootIndex) (c : kˣ) :
    pinnedTorusDefectProjection p M r (TorusDefectQuotient.torusWord _ a c) =
      (Gm.affinePointsEquiv (𝟙 (Spec (CommRingCat.of k)))).symm c ≫ (p.corootHom a).hom.hom := by
  rw [pinnedTorusDefectProjection, MonoidHom.comp_apply, chevalleyTorusDefectProjection_torusWord,
    chevalleyIso_map_corootPt]

end Pinning

end Langlands.Covering.BrylinskiDeligne
