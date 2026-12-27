import Langlands.Endoscopy.Rigid.Global.ReductivePair
import Langlands.Endoscopy.Rigid.Global.ReductiveCoefficients
import Langlands.Endoscopy.Rigid.SL2PairingLattice
import Langlands.GroupScheme.Torus.MaximalBaseChangeProof

/-! # Completion of a geometric fundamental group presentation -/

noncomputable section

namespace Langlands.Endoscopy.Rigid.Global

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Galois
open GroupScheme.AlgebraicFundamentalGroup
open scoped _root_.CategoryTheory.MonObj

universe u

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

variable {F : Type u} [Field F] [NumberField F] (ιF : PlaceEmbeddings F (AlgebraicClosure F))
  (v : Place F) {G : GroupScheme (Spec (CommRingCat.of F))} (a : Choice F G)

local notation "K" => AlgebraicClosure F
local notation "L" => Completion v
local notation "M" => AlgebraicClosure (Completion v)
local notation "B" => GroupScheme.baseChange (algebraBaseMap F (Completion v))
local notation "T" => CommGroupScheme.baseChange (algebraBaseMap F (Completion v))

/-- A maximal torus and derived cover over the completion, obtained from
the specified presentation over the number field. -/
def completedChoice : Choice L ((B).obj G) where
  torus := (T).obj a.torus
  inclusion := (B).map a.inclusion
  isMaximal := by
    have := a.isCover.isConnectedReductive.smooth
    have := a.isCover.isConnectedReductive.isAffineHom
    exact (maximalTorusBaseChange F L G a.torus a.inclusion a.isMaximal.1
      a.isMaximal.2.1).mp a.isMaximal
  derived := (B).obj a.derived
  cover := (B).obj a.cover
  derivedInclusion := (B).map a.derivedInclusion
  covering := (B).map a.covering
  isCover := a.isCover.fieldBaseChange L

private theorem comparePreimage {H : GroupScheme (Spec (CommRingCat.of F))}
    (p : H ⟶ G) {S : GroupScheme (Spec (CommRingCat.of F))} (j : S ⟶ G)
    (q : (B).obj H ⟶ (B).obj G) (he : (B).map p = q) :
    ∃ e : (B).obj (subgroupIntersection p j) ≅ subgroupIntersection q ((B).map j),
      e.hom ≫ subgroupIntersectionSnd q ((B).map j) = (B).map (subgroupIntersectionSnd p j) := by
  subst q
  exact ⟨subgroupIntersectionBaseChangeIso _ p j, Limits.PreservesPullback.iso_hom_snd _ _ _⟩

theorem completedChoice_scIso :
    ∃ e : (T).obj a.scTorus ≅ (completedChoice v a).scTorus,
      e.hom ≫ (completedChoice v a).scToTorus = completionMap v a.scToTorus := by
  obtain ⟨e, he⟩ := comparePreimage v (a.covering ≫ a.derivedInclusion) a.inclusion
    ((B).map a.covering ≫ (B).map a.derivedInclusion) (Functor.map_comp _ _ _)
  refine ⟨CommGroupScheme.isoOfGroupIso e, ?_⟩
  exact congrArg Additive.ofMul he

/-- Base change of cocharacters identifies the two coroot images. -/
theorem completionLattice_coroot :
    (a.corootImage K).map (completionLattice ιF v a.isMaximal.1).toLinearMap =
      (completedChoice v a).corootImage M := by
  obtain ⟨e, he⟩ := completedChoice_scIso v a
  let u := (completionLattice ιF v (S := a.scTorus) a.scPreimage_isTorus).trans
    (latticeEquiv («K» := M) e)
  have hu (x : a.scLattice K) :
      completionLattice ιF v a.isMaximal.1 (a.corootMap K x) =
        (completedChoice v a).corootMap M (u x) := by
    change completionLattice ιF v a.isMaximal.1 (latticeMap a.scToTorus x) =
      latticeMap (completedChoice v a).scToTorus
        (latticeMap e.hom (completionLattice ιF v (S := a.scTorus) a.scPreimage_isTorus x))
    rw [completionLattice_map ιF v a.scToTorus a.scPreimage_isTorus a.isMaximal.1,
      ← latticeMap_comp_apply, he]
    rfl
  apply le_antisymm
  · rintro _ ⟨_, ⟨x, rfl⟩, rfl⟩
    exact ⟨u x, (hu x).symm⟩
  · rintro _ ⟨z, rfl⟩
    obtain ⟨x, rfl⟩ := u.surjective z
    exact ⟨_, ⟨x, rfl⟩, hu x⟩

/-- Completion on the fundamental group, in matching presentations. -/
def completionAtChoice : a.atChoice K ≃ₗ[ℤ] (completedChoice v a).atChoice M :=
  Submodule.Quotient.equiv _ _ (completionLattice ιF v a.isMaximal.1)
    (completionLattice_coroot ιF v a)

theorem completionAtChoice_projection (x : a.lattice K) :
    completionAtChoice ιF v a (a.projection K x) =
      (completedChoice v a).projection M (completionLattice ιF v a.isMaximal.1 x) := rfl

theorem completionAtChoice_action (σ : Gal(M/L)) (x : a.atChoice K) :
    completionAtChoice ιF v a (a.galoisRepresentation K (decomp ιF v σ) x) =
      (completedChoice v a).galoisRepresentation M σ (completionAtChoice ιF v a x) := by
  obtain ⟨y, rfl⟩ := (a.corootImage K).mkQ_surjective x
  exact congrArg ((completedChoice v a).projection M)
    (completionLattice_action ιF v a.isMaximal.1 σ y)

end Langlands.Endoscopy.Rigid.Global
