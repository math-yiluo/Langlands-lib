import Langlands.Endoscopy.Weighted.CentralProjection.LieComparison
import Langlands.Endoscopy.Weighted.CentralProjection.ProjectedUnit
import Langlands.Endoscopy.Weighted.CentralProjection.NormalizedHaar
import Langlands.GroupScheme.Lie.AffineBracketFunctoriality
import Langlands.GroupScheme.Lie.Functoriality

/-! # Central projection with integral models and normalized quotient measures -/

noncomputable section

open CategoryTheory AlgebraicGeometry ValuativeRel MulAction
open scoped CategoryTheory.MonObj

namespace Langlands.Endoscopy.Weighted.CentralProjection

open GroupScheme Nonstandard Module

universe i v u

/-- A local field and the splitting extension in which the toral coordinates
are evaluated. Both rings of integers are kept as explicit models. -/
structure ModelField (E : Type u) [Field E] [ValuativeRel E] where
  F : Type u
  [field : Field F]
  [valued : ValuativeRel F]
  [top : TopologicalSpace F]
  [localField : IsNonarchimedeanLocalField F]
  R : CommRingCat.{u}
  S : Type u
  [ring : CommRing S]
  [rf : Algebra R F]
  [rs : Algebra R S]
  [re : Algebra R E]
  [se : Algebra S E]
  [tower : IsScalarTower R S E]
  f : F →ₐ[R] E
  integers : Valuation.Integers (valuation F) R
  comap : Valuation.Integers ((valuation E).comap f.toRingHom) R
  split : Valuation.Integers (valuation E) S

attribute [instance] ModelField.field ModelField.valued ModelField.top ModelField.localField
  ModelField.ring ModelField.rf ModelField.rs ModelField.re ModelField.se ModelField.tower

variable {E : Type u} [Field E] [ValuativeRel E]

/-- Read a rational tangent in a geometric torus chart. The point
used to put it in the torus need not be integral or rational. -/
def geometricConjugate {R : CommRingCat.{u}} {F : Type u} [Field F] [Algebra R F]
    [Algebra R E] (f : F →ₐ[R] E) {G : GroupScheme (Spec R)} [IsAffineHom G.X.hom]
    (g : Lie.AffinePoints G E) (y : Additive (lieKernel G F)) : Additive (lieKernel G E) :=
  GroupScheme.adjoint G E g (lieKernelMapLinear G f y)

/-- Integral models for an induced pair on the two sides of the projection.
The initial character lattices persist along the induction. A missing root
direction contributes the zero generator. -/
structure ProjectionNode (K : ModelField E) (D : BasedDatum.{i,v,v})
    (roots : Set D.I) (x : D.X →+ E) where
  G : GroupScheme (Spec K.R)
  H : GroupScheme (Spec K.R)
  [affG : IsAffineHom G.X.hom]
  [affH : IsAffineHom H.X.hom]
  [cot : Module.Finite K.R (Lie.identityCotangent G)]
  [dimG : FiniteDimensional K.F (Additive (lieKernel G K.F))]
  [dimH : FiniteDimensional K.F (Additive (lieKernel H K.F))]
  [top : TopologicalSpace (Additive (lieKernel G K.F))]
  [add : IsTopologicalAddGroup (Additive (lieKernel G K.F))]
  [scalar : ContinuousSMul K.F (Additive (lieKernel G K.F))]
  [sep : T2Space (Additive (lieKernel G K.F))]
  [lc : LocallyCompactSpace (Additive (lieKernel G K.F))]
  q : H ⟶ G
  c : CotangentGenerators G K.S D.X D.I
  b : CotangentGenerators H K.S (Dual ℤ (corootLattice D)) D.I
  support : ∀ i, i ∉ roots → c.root i = 0 ∧ b.root i = 0
  coords : CoverCoordinates D (AlgHom.id K.R E) c b q
  z : Additive (lieKernel G K.F)
  a : CenterTangent D E
  center : CenterCoordinates D K.f c z a
  centralOverE : ∀ g : Lie.AffinePoints G E,
    geometricConjugate K.f g z = lieKernelMapLinear G K.f z
  Γ : Type u
  [group : Group Γ]
  P : Type u
  [finite : Finite P]
  p₀ : P
  C : LieSide.{u,u,u,u,u,u,u,0} K.F Γ P (Additive (lieKernel G K.F))
  B : LieSide.{u,u,u,u,u,u,u,0} K.F Γ P (Additive (lieKernel H K.F))
  [cont : ContinuousSMul C.G (Additive (lieKernel G K.F))]
  j : B.G →* C.G
  [normal : j.range.Normal]
  pointsG : C.G ≃* Lie.AffinePoints G K.F
  pointsH : B.G ≃* Lie.AffinePoints H K.F
  onPoints : ∀ h, pointsG (j h) = pointsH h ≫ q.hom.hom
  actG : ∀ g y, g • y = GroupScheme.adjoint G K.F (pointsG g) y
  actH : ∀ h y, h • y = GroupScheme.adjoint H K.F (pointsH h) y
  conjugator : Lie.AffinePoints H E
  torus : c.toral (AlgHom.id K.R E) (geometricConjugate K.f (G := G)
    (conjugator ≫ q.hom.hom) (C.model.extend.symm C.model.x)) = x
  toral : c.rootCoord (AlgHom.id K.R E) (geometricConjugate K.f (G := G)
    (conjugator ≫ q.hom.hom) (C.model.extend.symm C.model.x)) = 0
  geometry : C.Comparison.{u,u,u,u,u,u} B j z (Lie.targetMapLieHom q K.F)
  closed : ∀ s, IsClosed (orbit C.G (C.model.point s))
  normalization : ∀ (s : C.model.Classes) (r : B.model.Classes) (t : C.family.incl.range),
    t.val⁻¹ • C.model.point s = z + Lie.targetMapLinear q K.F (B.model.point r) →
    IsStabilizer j (stabilizer C.G (C.model.point s))
      (stabilizer B.G (B.model.point r)) t.val →
    NormalizedHaar.{u,u,u,u,u,u} j (stabilizer C.G (C.model.point s))
      (stabilizer B.G (B.model.point r)) t.val (C.ν s) (B.ν r)

attribute [instance] ProjectionNode.affG ProjectionNode.affH ProjectionNode.cot
  ProjectionNode.dimG ProjectionNode.dimH ProjectionNode.top ProjectionNode.add
  ProjectionNode.scalar ProjectionNode.sep ProjectionNode.lc ProjectionNode.group
  ProjectionNode.finite ProjectionNode.cont ProjectionNode.normal

namespace ProjectionNode

variable {K : ModelField E} {D : BasedDatum.{i,v,v}} {roots : Set D.I} {x : D.X →+ E}
  (N : ProjectionNode K D roots x)

def geometricPoint : Additive (lieKernel N.H E) :=
  geometricConjugate K.f N.conjugator (N.B.model.extend.symm N.B.model.x)

def component : CoverTangent D E := N.b.toral (AlgHom.id K.R E) N.geometricPoint

def toralCover : Prop := N.b.rootCoord (AlgHom.id K.R E) N.geometricPoint = 0

def unitTestEq : Prop :=
  ∀ y : Additive (lieKernel N.H K.F),
    N.z + Lie.targetMapLinear N.q K.F y ∈ modelLattice N.G K.F ↔ y ∈ modelLattice N.H K.F

def original : ℂ := N.C.value N.p₀ (modelLattice N.G K.F)

def cover : ℂ := N.B.value N.p₀ (modelLattice N.H K.F)

end ProjectionNode

/-- At a node of the induction the positive central component belongs to
the integral model, and both actual class sums with unit tests coincide. -/
def ModelComparisonStatement : Prop :=
  ∀ {E : Type u} [Field E] [ValuativeRel E] {K : ModelField E} {D : BasedDatum.{i,v,v}}
    {roots : Set D.I} {x : D.X →+ E} (N : ProjectionNode K D roots x),
    RetainsUnit.{i} x →
      Splits (centralPull D) x N.a N.component ∧ Positive N.a ∧ Positive N.component ∧
      N.toralCover ∧ N.z ∈ modelLattice N.G K.F ∧ N.unitTestEq ∧ N.original = N.cover

end Langlands.Endoscopy.Weighted.CentralProjection
