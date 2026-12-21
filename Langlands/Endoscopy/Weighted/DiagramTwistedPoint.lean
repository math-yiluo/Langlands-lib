import Langlands.Endoscopy.Weighted.DiagramTorsionCoordinate
import Mathlib.GroupTheory.SemidirectProduct

/-! # The tame point of the twisted hyperspecial coset -/

noncomputable section
open CategoryTheory AlgebraicGeometry SemidirectProduct
open scoped CategoryTheory.MonObj ValuativeRel

namespace Langlands.Endoscopy.Weighted

open GroupScheme CharZeroLocalField

universe u v

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [CharZero F] {D : DiagramReference F}

local notation "𝔸" => CommAlgCat.of F (SeparableClosure F)

/-- The coordinate of a point in the semidirect product based at `δ`. -/
def diagramTwistedCoordinate {G : Type u} [Group G] {X : Type v}
    (B : TwistedSpace G X) (δ y : X) : G ⋊[MonoidHom.id (MulAut G)] (MulAut G) :=
  inl ((B.chart δ).symm y) * inr (B.ad δ)

/-- The two origins of the twisted space. The geometric origin acts by
`θ`. The rational integral origin defines the hyperspecial coset. -/
structure DiagramOrigin (Z : DiagramCentralCocycle D) {X : Type v}
    (B : TwistedSpace (D.G.affinePoints 𝔸) X) where
  δ : X
  action : (B.ad δ).toMonoidHom = D.G.affinePointsTarget D.θ.asIso.hom 𝔸
  tame : DiagramTorsion (residueChar F) D.θ
  x : D.G.affinePoints 𝔸
  unit : x ∈ unramifiedUnit D.M
  rational : Z.Rational x
  originAut : Aut D.G
  originAction : (B.ad (B.left x δ)).toMonoidHom = D.G.affinePointsTarget originAut.asIso.hom 𝔸
  integral : ∃ f : D.M.Hom D.M originAut.asIso.hom, IsIso f.hom

/-- The twisted point `η = s(ρ) δ` and its connected centralizer, with the
hyperspecial levels cut out both rationally and over the unramified field. -/
structure DiagramTwistedPoint {Z : DiagramCentralCocycle D} {X : Type v}
    {B : TwistedSpace (D.G.affinePoints 𝔸) X} (O : DiagramOrigin Z B)
    {ε : D.H.affinePoints 𝔸} {P : DiagramIntegralPair D ε} (A : DiagramTorsionPoint Z P) where
  twist : HyperspecialTwistData D.M B
  origin : twist.origin = B.left O.x O.δ
  action : twist.β = O.originAut
  base : twist.base = B.left (affinePointsTarget P.S.toGrp P.s 𝔸 A.ρ) O.δ
  unit : twist.base ∈ twist.unit
  torsion : DiagramTorsion (residueChar F) (diagramTwistedCoordinate B O.δ twist.base)
  transform : B.conj (D.C.affinePointsTarget (D.p ≫ D.i ≫ D.incl) 𝔸 P.g₀)⁻¹ twist.base =
    B.left (affinePointsTarget D.T.toGrp D.t 𝔸 A.ν) O.δ
  integral : ∃ f : D.M.Hom D.M twist.α.asIso.hom, IsIso f.hom
  restrict : P.s ≫ twist.α.asIso.hom = P.β.asIso.hom ≫ P.s
  red : IsConnectedReductive twist.D
  model : IntegralModel ↥𝒪[F] F twist.D
  intersection : IsIntersectedModel twist.i model D.M

/-- Every lift with the prescribed cocycle yields a tame twisted point
of the rational hyperspecial coset with these centralizer data. -/
def DiagramTwistedPointStatement : Prop :=
  ∀ {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F] {D : DiagramReference F},
    letI : IsAffineHom D.G.X.hom := D.redG.isAffineHom
    WaldspurgerGroupBound F D.G →
    let K := CommAlgCat.of F (SeparableClosure F)
    ∀ {Z : DiagramCentralCocycle D} {X : Type v} {B : TwistedSpace (D.G.affinePoints K) X}
      (O : DiagramOrigin Z B) {ε : D.H.affinePoints K} {P : DiagramIntegralPair D ε}
      (A : DiagramTorsionPoint Z P), Nonempty (DiagramTwistedPoint O A)

end Langlands.Endoscopy.Weighted
