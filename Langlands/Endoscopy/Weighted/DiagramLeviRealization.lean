import Langlands.Endoscopy.Weighted.DiagramSupport
import Langlands.Endoscopy.Weighted.DiagramGeometricExp
import Langlands.Endoscopy.Weighted.HyperspecialClassSupport

/-! # The rational Levi chart and finite order in the ambient realization -/

noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj ValuativeRel

namespace Langlands.Endoscopy.Weighted

open GroupScheme CharZeroLocalField Langlands.AlgebraicGeometry.PointTopology
open Langlands.Endoscopy.Weighted.Unramified

attribute [local instance] diagramTopology

universe a b d e m v

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [CharZero F] {D : DiagramReference F}
  {Z : DiagramCentralCocycle D} {X : Type v}
  {B : TwistedSpace (D.G.affinePoints (CommAlgCat.of F (SeparableClosure F))) X}
  {O : DiagramOrigin Z B} {P : InducedRegular.{a,b,d,0,e,0} F}
  {H : Type m} [Group H] [TopologicalSpace H] {R : CompactOrigin P.R H}

/-- The Levi on rational points with its intersected integral subgroup.
The two rational origins correspond to the same point of the Levi. -/
structure DiagramLeviModel (C : DiagramLevi (D := D) (Z := Z) (B := B) P R O) where
  f : rationalPoints D.G ≃* P.M
  continuous : letI : IsAffineHom D.G.X.hom := D.redG.isAffineHom
               letI : IsAffine D.G.X.left := isAffine_of_isAffineHom D.G.X.hom
               letI : TopologicalSpace (rationalPoints D.G) := rationalPointTopology F D.G.X
               Continuous f
  intersection : ∀ u, u ∈ D.M.integralPoints ↔ (f u).val ∈ P.R.measure.K
  geometric : ∀ u, C.coordinates.f (f u) = twistRationalMap F D.G u
  origin : P.L.X
  ambient : P.L.incl origin = P.R.point
  integral : C.coordinates.geometric origin = B.left O.x O.δ
  split : P.split ≤ P.R.space.centralizer P.R.point

/-- The original group bound excludes rational `p`-torsion. In compatible
Levi coordinates geometric finite order therefore gives prime-to-`p`
torsion in the ambient chart used for the compact decomposition. -/
def DiagramLeviRealizationStatement : Prop :=
  ∀ {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F] {D : DiagramReference F},
    letI : IsAffineHom D.G.X.hom := D.redG.isAffineHom
    WaldspurgerGroupBound F D.G →
    let p := residueChar F
    (∀ u : rationalPoints D.G, IsOfFinOrder u → DiagramTorsion p u) ∧
    ∀ {Z : DiagramCentralCocycle D} {X : Type v}
      {B : TwistedSpace (D.G.affinePoints (CommAlgCat.of F (SeparableClosure F))) X}
      {O : DiagramOrigin Z B} {P : InducedRegular.{a,b,d,0,e,0} F}
      {H : Type m} [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [T2Space H]
      {R : CompactOrigin P.R H} (C : DiagramLevi (D := D) (Z := Z) (B := B) P R O)
      (M : DiagramLeviModel C) (T : HyperspecialTwistData D.M B),
    T.origin = B.left O.x O.δ → Nonempty (AmbientUnitPosition P R.i R.x) →
    let j := twistRationalMap F D.G
    Function.Bijective (fun x : P.L.X =>
      (⟨C.coordinates.geometric x, C.source_rational x⟩ :
        {δ : X // Z.Rational ((B.chart O.δ).symm δ)})) ∧
    (∀ x : P.L.X, IsOfFinOrder (diagramTwistedCoordinate B O.δ (C.coordinates.geometric x)) →
      DiagramTorsion p (R.x (P.L.incl x))) ∧
    ∃ L : RationalLevi P T, (∀ u, L.f u = (M.f u).val) ∧
      (∀ x : P.L.X, L.point (C.coordinates.geometric x) = P.L.incl x) ∧
      (∀ δ, Z.Rational ((B.chart O.δ).symm δ) ↔ δ ∈ twistedCoset B j.range T.origin)


end Langlands.Endoscopy.Weighted
