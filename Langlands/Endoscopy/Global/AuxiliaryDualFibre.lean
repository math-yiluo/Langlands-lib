import Langlands.Endoscopy.Global.AuxiliaryFibreProduct
import Langlands.Endoscopy.Global.AuxiliaryRatio
import Langlands.Endoscopy.Global.KernelCharacter

/-! # Dual realization of the fibre product of two auxiliary z-extensions -/

noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
open Langlands.GroupScheme Langlands.GroupScheme.AlgebraicFundamentalGroup
open Langlands.Stabilization.Elliptic
open Langlands.Endoscopy.Generic Langlands.Endoscopy.Parameter
open Langlands.Endoscopy.TransferFactor (cocharacterMap)

set_option autoImplicit false

namespace Langlands.Endoscopy.Global

open AuxiliaryFibreProduct AuxiliaryRatio

variable {F : Type} [Field F] [NumberField F] {S : Setting F} {D : S.Datum}

namespace AuxiliaryDualFibre

set_option backward.isDefEq.respectTransparency false

/-- Matrix compatibility on dual maximal tori. The source subgroup `K` can be
the endoscopic extension or the Weil form of the source L-group. -/
def OnTori {G H : GroupScheme (Spec (CommRingCat.of F))}
    {L J : MatrixLGroup (Field.absoluteGaloisGroup F)}
    (p : G ⟶ H) (M : DualModel F G L) (N : DualModel F H J)
    {W : Type} [Group W] {K : Subgroup (ComplexGL J.n × W)}
    {U : Subgroup (ComplexGL L.n × W)} (φ : K →* U) : Prop :=
  ∃ (a : Choice F G) (b : Choice F H) (r : a.torus ⟶ b.torus),
    CommGroupScheme.groupHom r ≫ b.inclusion = a.inclusion ≫ p ∧
    ∀ (x : TorusDualPoints b) (hx : (N.embed b x, (1 : W)) ∈ K),
      (φ ⟨_, hx⟩).1.1 = M.embed a (dualPullback a b
        ((CommGroupScheme.baseChange (algebraBaseMap F (AlgebraicClosure F))).map r) x)

/-- The dual data of one auxiliary extension over the fixed realization. -/
structure Lift (R : Realization D) (z : ZExtension R.group.G) where
  L : MatrixLGroup (Field.absoluteGaloisGroup F)
  model : DualModel F z.H L
  embedding : D.datum.group →* (L.weilPullback S.projection.toMonoidHom).group
  continuous : Continuous embedding
  lies_over : ∀ x, (embedding x).1.2 = x.1.2
  injective : Function.Injective embedding
  dual : OnTori z.p model R.dualModel embedding
  projection : CentralDualProjection S.projection.toMonoidHom model z.i

variable {R : Realization D} {z t : ZExtension R.group.G}

/-- A standard L-map carries a splitting normalized by the source
projection to a splitting normalized by the target projection. -/
def SplitMap (A : Lift R z) {L : MatrixLGroup (Field.absoluteGaloisGroup F)}
    {M : DualModel F t.H L} (P : CentralDualProjection S.projection.toMonoidHom M t.i)
    (j : (A.L.weilPullback S.projection.toMonoidHom).group →*
      (L.weilPullback S.projection.toMonoidHom).group) : Prop :=
  ∃ (s : Field.absoluteGaloisGroup F →* ComplexGL A.L.n)
    (u : Field.absoluteGaloisGroup F →* ComplexGL L.n),
    IsSplittingSection A.model s ∧ IsSplittingSection M u ∧
    ∀ w (x : (A.L.weilPullback S.projection.toMonoidHom).group),
      x.val = (s (S.projection w), w) →
      (j x).val = (u (S.projection w), w) ∧ A.projection.map x = 1 ∧ P.map (j x) = 1

/-- The induced maps agree on the old dual group, have the two central
factorizations, and commute with restriction to the kernel tori. -/
structure Common (A : Lift R z) (B : Lift R t) where
  L : MatrixLGroup (Field.absoluteGaloisGroup F)
  model : DualModel F (fibre z t).H L
  projection : CentralDualProjection S.projection.toMonoidHom model (fibre z t).i
  maps : CompatibleLifts A.embedding B.embedding (L.weilPullback S.projection.toMonoidHom)
  dual_left : OnTori (left z t) model A.model maps.left
  dual_right : OnTori (right z t) model B.model maps.right
  dual : OnTori (fibre z t).p model R.dualModel (maps.left.comp A.embedding)
  split_left : SplitMap (t := fibre z t) A projection maps.left
  split_right : SplitMap (t := fibre z t) B projection maps.right
  restrict_left : ∀ x, projection.map (maps.left x) =
    (A.projection.map x).comp (cocharacterMap F (AlgebraicClosure F)
      (CommGroupScheme.prodFst z.Z t.Z)).toMultiplicative
  restrict_right : ∀ x, projection.map (maps.right x) =
    (B.projection.map x).comp (cocharacterMap F (AlgebraicClosure F)
      (CommGroupScheme.prodSnd z.Z t.Z)).toMultiplicative

end AuxiliaryDualFibre

/-- The dual central product for two quasi-split auxiliary extensions,
in matrix coordinates with the prescribed dual identifications. -/
def AuxiliaryDualFibreStatement : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (S : Setting F) (D : S.Datum) (R : Realization D)
    (z t : ZExtension R.group.G), IsQuasiSplit z.H → IsQuasiSplit t.H →
    ∀ (A : AuxiliaryDualFibre.Lift R z) (B : AuxiliaryDualFibre.Lift R t),
      Nonempty (AuxiliaryDualFibre.Common A B)

end Langlands.Endoscopy.Global
