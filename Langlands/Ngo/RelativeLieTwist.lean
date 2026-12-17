import Langlands.Ngo.Endoscopy.GroupTwist
import Langlands.GroupScheme.Lie.RelativeVectorBaseChangeProof
import Langlands.GroupScheme.Lie.RelativeVectorOfPoints

/-! # The relative Lie scheme of an outer twist -/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open CategoryTheory AlgebraicGeometry Opposite
open scoped CategoryTheory.MonObj
open Langlands.GroupScheme.Lie
universe u v

namespace Langlands.Ngo.TwistedGroup

variable {S : Scheme.{u}} {G : GroupScheme S} {D : Type v} [Group D]
  {ρ : EtaleRightTorsor S D} {a : D →* Aut G} (B : TwistedGroup ρ a)
  (V : RelativeVector G) (W : RelativeVector B.bundle)
  {T U : Over S}

/-- Apply the group trivialization over the split thickening of `T`. -/
def kernelChart (s : ρ.F.obj (op T)) : relativeKernel G T ≃ relativeKernel B.bundle T :=
  (B.chart (ρ.F.map (infinitesimalProj T).op s)).toEquiv.subtypeEquiv fun x => by
    change (infinitesimalZero T ≫ x = 1) ↔
      infinitesimalZero T ≫ B.chart (ρ.F.map (infinitesimalProj T).op s) x = 1
    rw [← B.naturality]
    exact (map_eq_one_iff _ (MulEquiv.injective _)).symm

/-- The Lie chart is the restriction of the group chart to the identity kernel. -/
def lieChart (s : ρ.F.obj (op T)) : (T ⟶ V.X) ≃ (T ⟶ W.X) :=
  (V.points T).trans ((B.kernelChart s).trans (W.points T).symm)

theorem lieChart_spec (s : ρ.F.obj (op T)) (x : T ⟶ V.X) :
    (W.points T (B.lieChart V W s x)).val =
      B.chart (ρ.F.map (infinitesimalProj T).op s) (V.points T x).val := by
  simp only [lieChart, Equiv.trans_apply, Equiv.apply_symm_apply]
  rfl

theorem lieChart_natural (f : U ⟶ T) (s : ρ.F.obj (op T)) (x : T ⟶ V.X) :
    B.lieChart V W (ρ.F.map f.op s) (f ≫ x) = f ≫ B.lieChart V W s x := by
  apply (W.points U).injective
  apply Subtype.ext
  rw [B.lieChart_spec, V.naturality, W.naturality, B.lieChart_spec, ← B.naturality,
    ← Functor.map_comp_apply, ← Functor.map_comp_apply, ← op_comp, ← op_comp,
    infinitesimalMap_proj]

theorem lieChart_adjoint (s : ρ.F.obj (op T)) (g : T ⟶ G.X) (x : T ⟶ V.X) :
    B.lieChart V W s (V.adjointAction.act g x) =
      W.adjointAction.act (B.chart s g) (B.lieChart V W s x) := by
  apply (W.points T).injective
  apply Subtype.ext
  rw [B.lieChart_spec, V.adjoint_spec, W.adjoint_spec, B.lieChart_spec,
    map_mul, map_mul, map_inv, B.naturality]

/-- Isomorphism of the relative Lie scheme induced by a group automorphism. -/
def lieIso (g : Aut G) : V.X ≅ V.X :=
  (relativeVectorBaseChange.1 g.asIso V V).choose

theorem lieIso_spec (g : Aut G) : IsRelativeVectorIso g.asIso V V (lieIso V g) :=
  (relativeVectorBaseChange.1 g.asIso V V).choose_spec.1

/-- The left action induced on the Lie scheme. -/
def lieAction (a : D →* Aut G) : D →* Aut V.X where
  toFun d := .of (lieIso V (a d))
  map_one' := by
    rw [map_one]
    apply Aut.ext
    apply Iso.ext
    change (lieIso V 1).hom = 𝟙 _
    apply (V.points _).injective
    apply Subtype.ext
    simpa using lieIso_spec V 1 V.X (𝟙 _)
  map_mul' d e := by
    rw [map_mul]
    apply Aut.ext
    apply Iso.ext
    change (lieIso V (a d * a e)).hom = (lieIso V (a e)).hom ≫ (lieIso V (a d)).hom
    apply (V.points _).injective
    apply Subtype.ext
    rw [← Category.id_comp (lieIso V (a d * a e)).hom, lieIso_spec,
      lieIso_spec, ← Category.id_comp (lieIso V (a e)).hom, lieIso_spec, Category.assoc]
    rfl

/-- The actual relative Lie scheme of the twisted group as a twist. -/
def lieTwist : TwistedSpace ρ (lieAction V a) where
  bundle := W.X
  chart := B.lieChart V W
  naturality := B.lieChart_natural V W
  changeFrame {T} s d x := by
    apply (W.points T).injective
    apply Subtype.ext
    rw [B.lieChart_spec, B.lieChart_spec, ρ.restrict_act]
    change B.chart (ρ.act _ (LocallyConstant.const (infinitesimal T).left d)) _ =
      B.chart _ (V.points T (x ≫ (lieIso V (a d)).hom)).val
    rw [B.changeFrame, lieIso_spec]

end Langlands.Ngo.TwistedGroup
