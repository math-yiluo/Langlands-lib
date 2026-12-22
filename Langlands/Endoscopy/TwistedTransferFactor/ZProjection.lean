import Langlands.Endoscopy.TwistedTransferFactor.ZPairMatrix
import Langlands.Endoscopy.TwistedTransferFactor.ZCentreExact

/-! # The dual of the central kernel of a z-extension -/

noncomputable section
open CategoryTheory AlgebraicGeometry Topology

namespace Langlands.Endoscopy.TwistedTransferFactor

open Parameter Generic Data Langlands.GroupScheme CentreLattice
open Langlands.GroupScheme.AlgebraicFundamentalGroup

universe u v
attribute [local instance] pointsTopology

namespace ZPair

/-- The character module of the dual of the central torus in a z-extension. -/
abbrev Central {F : Type v} [Field F] (E : Type v) [Field E] [Algebra F E]
    {H : GroupScheme (Spec (CommRingCat.of F))} (z : ZExtension H) :=
  fundamentalGroup F z.Z.toGrp E z.isZExtension.induced.isTorus.isConnectedReductive_of_fieldSplitting

variable {W : Type u} [Group W] [TopologicalSpace W]
  {L : TwistedMatrixLGroup W} {a : W → ComplexGL L.n}
  {D : EndoscopicDatum L a} {J : MatrixLGroup W}
  {F : Type v} [Field F] {E : Type v} [Field E] [Algebra F E]
  {H : GroupScheme (Spec (CommRingCat.of F))} {z : ZExtension H}
  (d : DualRealization D E z J)

/-- On the new centre the projection to the dual kernel torus is restriction
along the inclusion. It kills the entire old dual group. -/
def IsProjection (π : (target J).ker →* Points (Central E z)) : Prop :=
  ∀ y x h, y.val = d.new x * d.i h → π y = pull (inclusion E z) x

/-- Projection on the dual groups, specified by its restriction to the centre. -/
def project : (target J).ker →* Points (Central E z) :=
  Classical.epsilon (IsProjection d)

end ZPair

open ZPair

/-- The complex dual of a z-extension is exact on points, with the quotient topology. -/
def ZProjectionStatement : Prop :=
  ∀ {W : Type u} [Group W] [TopologicalSpace W] [IsTopologicalGroup W]
    {L : TwistedMatrixLGroup W} {a : W → ComplexGL L.n} (D : EndoscopicDatum L a)
    (F E : Type v) [Field F] [Field E] [Algebra F E] [IsSepClosure F E]
    (H : GroupScheme (Spec (CommRingCat.of F))) (z : ZExtension H)
    (J : MatrixLGroup W) (d : DualRealization D E z J),
    IsClosed (J.dual : Set (ComplexGL J.n)) →
    IsProjection d (project d) ∧
    (∀ π, IsProjection d π → π = project d) ∧
    IsOpenMap (project d) ∧ IsQuotientMap (project d) ∧
    ∀ y : (target J).ker, project d y = 1 ↔ y.val ∈ d.i.range

end Langlands.Endoscopy.TwistedTransferFactor
