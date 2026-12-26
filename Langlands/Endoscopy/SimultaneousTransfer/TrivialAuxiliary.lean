import Langlands.Geometry.Building.DepthZero.GeneralLinear.CentralizerZero
import Langlands.Endoscopy.SimultaneousTransfer.Auxiliary
import Langlands.GroupScheme.CentralIsogeny.Basic
import Langlands.GroupScheme.ClosedSubgroupMonomorphism
import Langlands.GroupScheme.InnerAutomorphismHom
import Langlands.GroupScheme.Torus.HeightExistence
import Langlands.GroupScheme.Torus.SplitSolvableProof
import Langlands.GroupScheme.Torus.SurjectionIsogenySectionProof
import Langlands.GroupScheme.UnitSubgroup

/-! # The identity auxiliary extension and the rank-zero torus -/

noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
namespace Langlands.Endoscopy.SimultaneousTransfer
open Langlands.GroupScheme
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000
set_option synthInstance.maxHeartbeats 60000

universe u
variable {F : Type u} [Field F]

/-- With the identity quotient, the central extension has rank-zero kernel. -/
def Auxiliary.identity {H : GroupScheme (Spec (CommRingCat.of F))} [IsSeparated H.X.hom]
    {θ : H ≅ H} (h : IsQuasiSplit H) (hi : GeometricallyInner θ) : Auxiliary θ θ where
  C := trivialCommGroupScheme _
  affineCenter := by change IsAffine (Spec (CommRingCat.of F)); infer_instance
  i := kernelUnit H
  π := 𝟙 H
  induced := Langlands.Geometry.Building.GeneralLinearParahoric.isInducedTorus_of_isSplitTorus
    _ (isSplitTorus_trivial _)
  closed := kernelUnit_isClosedSubgroup H
  central := by
    rw [isCentral_iff_range_le_center, range_kernelUnit]
    exact fun T => (bot_le : (⊥ : Subgroup (T ⟶ H.X)) ≤ (center H).carrier T)
  quotient := by
    obtain ⟨hf, hs, hl⟩ := (isCentralIsogeny_id H).fppf
    refine ⟨hf, hl, hs, ?_⟩
    rw [range_kernelUnit]
    refine SubgroupFunctor.ext fun T => Subgroup.ext fun x => ?_
    rw [mem_range_kernelι_iff, Grp.id_hom_hom, Category.comp_id]
    rfl
  upstairs := h
  downstairs := h
  innerUp := hi
  innerDown := hi
  intertwines := by simp

namespace PointTarget

private theorem maximal {G H : GroupScheme (Spec (CommRingCat.of F))}
    (i : H ⟶ G) (f : G ⟶ H) (hi : IsClosedSubgroup i) (e : f ≫ i = 𝟙 G) : IsIso f := by
  have := hi.mono_overHom
  refine ⟨i, e, ?_⟩
  apply Grp.hom_ext
  apply (cancel_mono i.hom.hom).mp
  change ((i ≫ f) ≫ i).hom.hom = ((𝟙 H) ≫ i).hom.hom
  rw [Category.assoc, e, Category.comp_id, Category.id_comp]

theorem splitPair (T : CommGroupScheme (Spec (CommRingCat.of F)))
    (h : IsSplitTorus T.toGrp) : IsBorelPair (𝟙 T.toGrp) (𝟙 T.toGrp) := by
  have hc : IsClosedSubgroup (𝟙 T.toGrp) := by
    change IsClosedImmersion (𝟙 T.X.left)
    infer_instance
  exact ⟨⟨hc, h.smooth, h.connectedSpace, h.isSolvableGroupScheme,
      fun _ i f hi _ _ _ e => maximal i f hi e⟩,
    ⟨h.isTorus, hc, fun _ i f _ hi e => maximal i f hi e⟩, 𝟙 _, Category.id_comp _⟩

theorem quasiSplit (T : CommGroupScheme (Spec (CommRingCat.of F)))
    (h : IsSplitTorus T.toGrp) : IsQuasiSplit T.toGrp := by
  refine ⟨h.isConnectedReductive, T.toGrp, 𝟙 _, (splitPair T h).1, ?_⟩
  let b := toAlgebraicClosure F
  rw [CategoryTheory.Functor.map_id]
  exact (splitPair ((CommGroupScheme.baseChange b).obj T) (h.baseChange b)).1

/-- The point as a group scheme over the base field. -/
abbrev group (F : Type u) [Field F] := (trivialCommGroupScheme (Spec (CommRingCat.of F))).toGrp

abbrev twist (F : Type u) [Field F] := Iso.refl (group F)

instance points : Subsingleton (rationalPoints (group F)) :=
  ⟨fun _ _ => CartesianMonoidalCategory.toUnit_unique _ _⟩

instance affine : IsAffine (group F).X.left := by
  change IsAffine (Spec (CommRingCat.of F))
  infer_instance

instance affineHom : IsAffineHom (group F).X.hom := by
  change IsAffineHom (𝟙 (Spec (CommRingCat.of F)))
  infer_instance

instance smooth : Smooth (group F).X.hom := (isSplitTorus_trivial _).smooth

/-- On the point both twists are the identity. -/
def extension (F : Type u) [Field F] : Auxiliary (twist F) (twist F) :=
  Auxiliary.identity (quasiSplit (trivialCommGroupScheme _) (isSplitTorus_trivial _)) (by
    refine ⟨1, Iso.ext ?_⟩
    rw [innerIso_one_hom]
    exact (GroupScheme.baseChange (toAlgebraicClosure F)).map_id (group F))

theorem semisimple (p : rationalPoints (group F)) : TwistedSemisimple (twist F) p := by
  let b := toAlgebraicClosure F
  let T := (CommGroupScheme.baseChange b).obj (trivialCommGroupScheme (Spec (CommRingCat.of F)))
  let a := (GroupScheme.baseChange b).mapIso (adjointAt (twist F) p)
  refine ⟨T.toGrp, T, 𝟙 T.toGrp, 𝟙 T.toGrp,
    splitPair T ((isSplitTorus_trivial _).baseChange b), a, a, ?_, ?_⟩
  all_goals exact (Category.id_comp a.hom).trans (Category.comp_id a.hom).symm

/-- The full twisted centralizer and its neutral component are trivial. -/
def model (p : rationalPoints (group F)) : RegularModel (twist F) p where
  semisimple := semisimple p
  Z := group F
  i := 𝟙 _
  represents := by
    refine ⟨by rw [Grp.id_hom_hom]; infer_instance, SubgroupFunctor.ext fun T =>
      Subgroup.ext fun x => ?_⟩
    rw [SubgroupFunctor.mem_range, mem_endomorphismFixedSubgroup]
    exact iff_of_true ⟨x, CartesianMonoidalCategory.toUnit_unique _ _⟩
      (CartesianMonoidalCategory.toUnit_unique _ _)
  commutative := (trivialCommGroupScheme _).comm
  torus := by
    have := (isSplitTorus_trivial (Spec (CommRingCat.of F))).connectedSpace
    let j : group F ⟶ group F := 𝟙 _
    have : IsOpenImmersion j.hom.hom.left := by
      change IsOpenImmersion (𝟙 (group F).X.left)
      infer_instance
    have : IsClosedImmersion j.hom.hom.left := by
      change IsClosedImmersion (𝟙 (group F).X.left)
      infer_instance
    let e := IdentityComponent.isoOfIsOpenImmersion (group F) j
    exact (IsSplitTorus.of_iso e.symm (isSplitTorus_trivial _)).isTorus

/-- The sole regular point. -/
def regular (F : Type u) [Field F] : Regular (twist F) := ⟨1, ⟨model 1⟩⟩

def projection (p : Regular (twist F)) : (extension F).Projection p where
  toSemisimpleModel := (model ((extension F).project p.val)).toSemisimpleModel
  le := fun _ _ => Subsingleton.elim _ _
  fixes := fun _ _ => Subsingleton.elim _ _

theorem geometric (p q : rationalPoints (group F)) : geometricConjugate (twist F) p q := by
  rw [Subsingleton.elim q p]
  refine ⟨1, ?_⟩
  rw [TwistedSpace.conj, inv_one, TwistedSpace.one_left, TwistedSpace.right_one]

/-- The unique point represents its whole stable class. -/
def representatives (p : Regular (twist F)) : StableRepresentatives (twist F) p where
  reps := {p}
  stable := fun _ _ => geometric _ _
  covers := fun _ _ => ⟨p, Finset.mem_singleton_self _, 1, Subsingleton.elim _ _⟩
  unique := fun _ _ _ _ _ _ => Subtype.ext (Subsingleton.elim _ _)

end PointTarget
end Langlands.Endoscopy.SimultaneousTransfer
