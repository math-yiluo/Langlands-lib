import Langlands.Covering.BrylinskiDeligne.FullSteinbergGroup
import Langlands.Covering.BrylinskiDeligne.PinnedSteinbergTorusAction

/-!
# The full Steinberg group of a pinned split group

The signed root points of a Chevalley model satisfy the relations (A), (B) and (B′) together, so
the full Steinberg group of the integral Chevalley data projects to the rational points of every
split group with a pinning, and the pinned torus acts on it compatibly with conjugation.

The presentation data `chevalleySteinbergData D .atLeastTwo` is used throughout; the full
Steinberg group forgets the rank branch, so the choice of branch plays no role.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Covering.BrylinskiDeligne

open Langlands.GroupScheme Langlands.GroupScheme.SplitExistence
open Langlands.GroupTheory

section ChevalleyPoints

variable {J X Y : Type u} [AddCommGroup X] [AddCommGroup Y] {P : RootDatum J X Y}
  {b : P.Base} (D : ChevalleyLieData P b) [Finite J] [P.IsReduced]

/-- Changing the rank branch of the Chevalley presentation data gives the Chevalley presentation
data of the new branch. -/
@[simp]
theorem chevalleySteinbergData_withRank (r r' : SteinbergRank) :
    (chevalleySteinbergData D r).withRank r' = chevalleySteinbergData D r' :=
  rfl

variable {k : Type u} [Field k] (M : D.toChevalleyData.ChevGroup k)

/-- The signed root points satisfy (A), (B) and (B′) together. -/
theorem chevalleySteinbergData_satisfiesFullSteinbergRelations (r : SteinbergRank) :
    (chevalleySteinbergData D r).SatisfiesFullSteinbergRelations
      (fun j t ↦ M.steinbergX j t) :=
  ⟨chevalleySteinbergData_satisfiesSteinbergRelations D M .one,
    chevalleySteinbergData_satisfiesSteinbergRelations D M .atLeastTwo⟩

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

/-- The signed root points of the supplied split group satisfy (A), (B) and (B′) together. -/
theorem pinnedSteinbergRoot_satisfiesFullSteinbergRelations :
    (chevalleySteinbergData D .atLeastTwo).SatisfiesFullSteinbergRelations
      (pinnedSteinbergRoot p M) :=
  SteinbergPresentationData.satisfiesFullSteinbergRelations_map _
    (chevalleySteinbergData_satisfiesFullSteinbergRelations D M .atLeastTwo)
    (rationalPoints.map (p.chevalleyIso M).groupIso.hom)

/-- The signed root points of the supplied split group satisfy torus multiplicativity (C). -/
theorem pinnedSteinbergRoot_satisfiesTorusRelations :
    (chevalleySteinbergData D .atLeastTwo).SatisfiesTorusRelations (pinnedSteinbergRoot p M) :=
  SteinbergPresentationData.satisfiesTorusRelations_map _
    (chevalleySteinbergData_satisfiesTorusRelations D M .atLeastTwo)
    (rationalPoints.map (p.chevalleyIso M).groupIso.hom)

/-- The projection from the full Steinberg group to the rational points of the supplied split
group, sending each root generator to the signed root point. -/
def pinnedFullSteinbergProjection :
    FullSteinbergGroup k (chevalleySteinbergData D .atLeastTwo) →* rationalPoints G :=
  FullSteinbergGroup.evaluate _ (pinnedSteinbergRoot p M)
    (pinnedSteinbergRoot_satisfiesFullSteinbergRelations p M)

/-- The projection from the full torus-defect quotient to the rational points of the supplied
split group. -/
def pinnedFullTorusDefectProjection :
    FullTorusDefectQuotient k (chevalleySteinbergData D .atLeastTwo) →* rationalPoints G :=
  FullTorusDefectQuotient.evaluate _ (pinnedSteinbergRoot p M)
    (pinnedSteinbergRoot_satisfiesFullSteinbergRelations p M)
    (pinnedSteinbergRoot_satisfiesTorusRelations p M)

@[simp]
theorem pinnedFullSteinbergProjection_rootGenerator (a : p.rootIndex) (t : k) :
    pinnedFullSteinbergProjection p M (FullSteinbergGroup.rootGenerator _ a t) =
      pinnedSteinbergRoot p M a t :=
  FullSteinbergGroup.evaluate_rootGenerator _ _ _ a t

@[simp]
theorem pinnedFullTorusDefectProjection_rootGenerator (a : p.rootIndex) (t : k) :
    pinnedFullTorusDefectProjection p M (FullTorusDefectQuotient.rootGenerator _ a t) =
      pinnedSteinbergRoot p M a t :=
  FullTorusDefectQuotient.evaluate_rootGenerator _ _ _ _ a t

/-- The projection factors through the full torus-defect quotient. -/
theorem pinnedFullTorusDefectProjection_comp :
    (pinnedFullTorusDefectProjection p M).comp (FullSteinbergGroup.toTorusDefectQuotient _) =
      pinnedFullSteinbergProjection p M :=
  FullSteinbergGroup.evaluate_comp_toTorusDefectQuotient _ _ _ _

/-- On the Steinberg group of either rank branch, the projection from the full Steinberg group
restricts to the projection of that branch. -/
theorem pinnedFullSteinbergProjection_comp_ofSteinberg (r : SteinbergRank) :
    (pinnedFullSteinbergProjection p M).comp (FullSteinbergGroup.ofSteinberg _ r) =
      pinnedSteinbergProjection p M r :=
  SteinbergGroup.hom_ext _ fun a t => by
    simp only [MonoidHom.comp_apply, FullSteinbergGroup.ofSteinberg_rootGenerator,
      pinnedFullSteinbergProjection_rootGenerator]
    exact (pinnedSteinbergProjection_rootGenerator p M r a t).symm

/-- A torus word goes to the actual coroot of the pinning evaluated at the unit. -/
theorem pinnedFullSteinbergProjection_torusWord (a : p.rootIndex) (c : kˣ) :
    pinnedFullSteinbergProjection p M (FullSteinbergGroup.torusWord _ a c) =
      (Gm.affinePointsEquiv (𝟙 (Spec (CommRingCat.of k)))).symm c ≫ (p.corootHom a).hom.hom := by
  rw [← pinnedSteinbergProjection_torusWord p M .atLeastTwo a c, FullSteinbergGroup.torusWord,
    SteinbergGroup.torusWord, SteinbergPresentationData.map_torusWord,
    SteinbergPresentationData.map_torusWord]
  simp only [pinnedFullSteinbergProjection_rootGenerator, pinnedSteinbergProjection_rootGenerator]

/-- On the full torus-defect quotient, a torus word also goes to the actual coroot of the
pinning evaluated at the unit. -/
theorem pinnedFullTorusDefectProjection_torusWord (a : p.rootIndex) (c : kˣ) :
    pinnedFullTorusDefectProjection p M (FullTorusDefectQuotient.torusWord _ a c) =
      (Gm.affinePointsEquiv (𝟙 (Spec (CommRingCat.of k)))).symm c ≫ (p.corootHom a).hom.hom := by
  rw [← FullSteinbergGroup.toTorusDefectQuotient_torusWord, ← MonoidHom.comp_apply,
    pinnedFullTorusDefectProjection_comp, pinnedFullSteinbergProjection_torusWord]

/-- Every torus defect lies in the kernel of the projection. -/
theorem pinnedFullSteinbergProjection_torusDefect (a : p.rootIndex) (c d : kˣ) :
    pinnedFullSteinbergProjection p M (FullSteinbergGroup.torusDefect _ a c d) = 1 := by
  rw [← pinnedFullTorusDefectProjection_comp, MonoidHom.comp_apply,
    MonoidHom.mem_ker.1 (FullSteinbergGroup.torusDefect_mem_ker _ a c d), map_one]

/-- If the projection from the full torus-defect quotient is injective, the kernel of the
projection from the full Steinberg group is the normal closure of the torus defects. -/
theorem ker_pinnedFullSteinbergProjection_of_injective
    (h : Function.Injective (pinnedFullTorusDefectProjection p M)) :
    (pinnedFullSteinbergProjection p M).ker =
      Subgroup.normalClosure (⋃ (a : p.rootIndex) (c : kˣ) (d : kˣ),
        {FullSteinbergGroup.torusDefect (chevalleySteinbergData D .atLeastTwo) a c d}) := by
  rw [← FullSteinbergGroup.ker_toTorusDefectQuotient, ← pinnedFullTorusDefectProjection_comp,
    ← MonoidHom.comap_ker, (MonoidHom.ker_eq_bot_iff _).2 h, MonoidHom.comap_bot]

/-- The pinned torus acts on the full Steinberg group by multiplying each root parameter by the
value of its root character. -/
def pinnedFullSteinbergTorusAction :
    rationalPoints p.torus.toGrp →*
      MulAut (FullSteinbergGroup k (chevalleySteinbergData D .atLeastTwo)) :=
  (FullSteinbergGroup.characterAction _).comp (pinnedTorusRootCharacters p .atLeastTwo)

/-- The same torus action on the full torus-defect quotient. -/
def pinnedFullTorusDefectTorusAction :
    rationalPoints p.torus.toGrp →*
      MulAut (FullTorusDefectQuotient k (chevalleySteinbergData D .atLeastTwo)) :=
  (FullTorusDefectQuotient.characterAction _).comp (pinnedTorusRootCharacters p .atLeastTwo)

@[simp]
theorem pinnedFullSteinbergTorusAction_rootGenerator (t : rationalPoints p.torus.toGrp)
    (a : p.rootIndex) (s : k) :
    pinnedFullSteinbergTorusAction p (D := D) t (FullSteinbergGroup.rootGenerator _ a s) =
      FullSteinbergGroup.rootGenerator _ a
        ((rationalCharacterEval ((rationalCharacters.equivCharacterLattice p.torus).symm
          (p.rootDatum.root a)) t : k) * s) :=
  FullSteinbergGroup.characterAction_rootGenerator _ _ a s

@[simp]
theorem pinnedFullTorusDefectTorusAction_rootGenerator (t : rationalPoints p.torus.toGrp)
    (a : p.rootIndex) (s : k) :
    pinnedFullTorusDefectTorusAction p (D := D) t (FullTorusDefectQuotient.rootGenerator _ a s) =
      FullTorusDefectQuotient.rootGenerator _ a
        ((rationalCharacterEval ((rationalCharacters.equivCharacterLattice p.torus).symm
          (p.rootDatum.root a)) t : k) * s) :=
  FullTorusDefectQuotient.characterAction_rootGenerator _ _ a s

/-- The projection intertwines the action of the torus with conjugation on the actual rational
points. -/
theorem pinnedFullSteinbergProjection_torusAction (t : rationalPoints p.torus.toGrp)
    (g : FullSteinbergGroup k (chevalleySteinbergData D .atLeastTwo)) :
    pinnedFullSteinbergProjection p M (pinnedFullSteinbergTorusAction p t g) =
      MulAut.conj (rationalPoints.map p.inclusion t) (pinnedFullSteinbergProjection p M g) := by
  let π := pinnedFullSteinbergProjection p M
  have h : π.comp (pinnedFullSteinbergTorusAction p t).toMonoidHom =
      (MulAut.conj (rationalPoints.map p.inclusion t)).toMonoidHom.comp π := by
    refine FullSteinbergGroup.hom_ext _ fun a s => ?_
    simp only [π, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom,
      pinnedFullSteinbergTorusAction_rootGenerator, pinnedFullSteinbergProjection_rootGenerator]
    exact (pinnedSteinbergRoot_conj p M t a s).symm
  exact DFunLike.congr_fun h g

/-- The projection from the full torus-defect quotient also intertwines the torus action with
conjugation. -/
theorem pinnedFullTorusDefectProjection_torusAction (t : rationalPoints p.torus.toGrp)
    (g : FullTorusDefectQuotient k (chevalleySteinbergData D .atLeastTwo)) :
    pinnedFullTorusDefectProjection p M (pinnedFullTorusDefectTorusAction p t g) =
      MulAut.conj (rationalPoints.map p.inclusion t) (pinnedFullTorusDefectProjection p M g) := by
  let π := pinnedFullTorusDefectProjection p M
  have h : π.comp (pinnedFullTorusDefectTorusAction p t).toMonoidHom =
      (MulAut.conj (rationalPoints.map p.inclusion t)).toMonoidHom.comp π := by
    refine FullTorusDefectQuotient.hom_ext _ fun a s => ?_
    simp only [π, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom,
      pinnedFullTorusDefectTorusAction, FullTorusDefectQuotient.characterAction_rootGenerator,
      pinnedFullTorusDefectProjection_rootGenerator]
    exact (pinnedSteinbergRoot_conj p M t a s).symm
  exact DFunLike.congr_fun h g

/-- The map to the full torus-defect quotient intertwines the two torus actions. -/
theorem toTorusDefectQuotient_pinnedFullSteinbergTorusAction (t : rationalPoints p.torus.toGrp)
    (g : FullSteinbergGroup k (chevalleySteinbergData D .atLeastTwo)) :
    FullSteinbergGroup.toTorusDefectQuotient _ (pinnedFullSteinbergTorusAction p t g) =
      pinnedFullTorusDefectTorusAction p t (FullSteinbergGroup.toTorusDefectQuotient _ g) :=
  FullSteinbergGroup.toTorusDefectQuotient_characterAction _ _ g

/-- When the projection from the full Steinberg group is a universal central extension, the
torus action agrees with the unique lift of conjugation. -/
theorem pinnedFullSteinbergTorusAction_eq_liftAut
    (h : IsUniversalCentralExtension.{u} (pinnedFullSteinbergProjection p M))
    (t : rationalPoints p.torus.toGrp) :
    pinnedFullSteinbergTorusAction p (D := D) t =
      h.liftAut (MulAut.conj (rationalPoints.map p.inclusion t)) :=
  h.liftAut_unique _ _ (pinnedFullSteinbergProjection_torusAction p M t)

end Pinning

end Langlands.Covering.BrylinskiDeligne
