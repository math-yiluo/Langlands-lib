import Langlands.Endoscopy.Weighted.DiagramWeylQuotient

/-! # The integral torus correction in the simultaneous change of diagram -/

noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj ValuativeRel

namespace Langlands.Endoscopy.Weighted

open GroupScheme CharZeroLocalField

universe u v

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [CharZero F] {D : DiagramReference F}
  {Z : DiagramCentralCocycle D} {X : Type v}
  {B : TwistedSpace (D.G.affinePoints (CommAlgCat.of F (SeparableClosure F))) X}
  {O : DiagramOrigin Z B} {ε : D.H.affinePoints (CommAlgCat.of F (SeparableClosure F))}
  {Q : DiagramUnramified O ε} {A : DiagramWeylMove Q}
  {M : DiagramIntegralCover D.M} {N : DiagramIntegralCover Q.point.model}

local notation "Ω" => SeparableClosure F
local notation "𝔸" => CommAlgCat.of F (SeparableClosure F)

/-- The change of geometric coordinates about the common point `ν`. -/
def DiagramWeylMove.coordinate (A : DiagramWeylMove Q)
    (x : affinePoints D.T.toGrp 𝔸) : affinePoints D.T.toGrp 𝔸 :=
  Q.coordinate.ν * diagramExtensionPoints (CommGroupScheme.groupHom A.w.hom) (Q.coordinate.ν⁻¹ * x)

namespace DiagramIntegralWeyl

variable (I : DiagramIntegralWeyl A M N)

/-- The lift of `g₀` to the ambient simply connected group. -/
def lift : M.sc.affinePoints 𝔸 := D.C.affinePointsTarget I.first 𝔸 Q.pair.g₀

/-- The difference `t` of the two representatives in reference position. -/
def difference : M.sc.affinePoints 𝔸 :=
  (D.C.affinePointsTarget I.first 𝔸 I.n)⁻¹ *
    MulAut.conj I.lift (N.sc.affinePointsTarget I.second 𝔸 I.a)

/-- The new final conjugator `t⋄` in the original position. -/
def last : M.sc.affinePoints 𝔸 := MulAut.conj I.lift⁻¹ I.difference

/-- The product of the two new conjugators, projected into the original group. -/
def total : D.G.affinePoints 𝔸 :=
  D.C.affinePointsTarget (D.p ≫ D.i ≫ D.incl) 𝔸 (I.n * Q.pair.g₀) *
    M.sc.affinePointsTarget (M.p ≫ M.d) 𝔸 I.last

/-- The integral and geometric identities of the modified diagram. -/
structure Change : Prop where
  unitH : I.m⁻¹ * Q.pair.h ∈ unramifiedUnit Q.pair.MH
  unitC : I.n * Q.pair.g₀ ∈ unramifiedUnit D.L
  unitG : D.C.affinePointsTarget (D.p ≫ D.i ≫ D.incl) 𝔸 (I.n * Q.pair.g₀) ∈ unramifiedUnit D.M
  unitT : I.difference ∈ unramifiedUnit M.model
  unitLast : I.last ∈ unramifiedUnit M.model
  conjH : GeometricLie.ConjugatesTori Ω (Q.pair.b ≫ Q.pair.k) D.u
    (D.Hsc.affinePointsTarget (D.l ≫ D.j) 𝔸 (I.m⁻¹ * Q.pair.h)) A.target
  conjG : GeometricLie.ConjugatesTori Ω Q.pair.s D.t
    (D.C.affinePointsTarget (D.p ≫ D.i ≫ D.incl) 𝔸 (I.n * Q.pair.g₀)) A.source
  toral : ∃ s ∈ unramifiedUnit Q.pair.MS, ∃ t ∈ unramifiedUnit D.Q,
    M.sc.affinePointsTarget (M.p ≫ M.d) 𝔸 I.last = affinePointsTarget Q.pair.S.toGrp Q.pair.s 𝔸 s ∧
    M.sc.affinePointsTarget (M.p ≫ M.d) 𝔸 I.difference = affinePointsTarget D.T.toGrp D.t 𝔸 t ∧
    diagramExtensionPoints (CommGroupScheme.groupHom Q.pair.c.hom) s = t ∧
    diagramExtensionPoints (CommGroupScheme.groupHom A.w.inv) Q.coordinate.ν =
      t * (affinePointsTarget D.T.toGrp D.α.asIso.hom 𝔸 t)⁻¹ * Q.coordinate.ν
  finalMap : GeometricLie.ConjugatesTori Ω Q.pair.s Q.pair.s
    (M.sc.affinePointsTarget (M.p ≫ M.d) 𝔸 I.last) (Iso.refl _)
  transform : B.conj I.total⁻¹ Q.point.twist.base =
    B.left (affinePointsTarget D.T.toGrp D.t 𝔸 Q.coordinate.ν) O.δ
  image : diagramExtensionPoints A.projection Q.coordinate.ν =
    diagramExtensionPoints (CommGroupScheme.groupHom A.target.hom) Q.pair.e
  family : ∀ x y,
    (B.conj (D.C.affinePointsTarget (D.p ≫ D.i ≫ D.incl) 𝔸 Q.pair.g₀)⁻¹ y =
      B.left (affinePointsTarget D.T.toGrp D.t 𝔸 x) O.δ ↔
    B.conj I.total⁻¹ y = B.left (affinePointsTarget D.T.toGrp D.t 𝔸 (A.coordinate x)) O.δ) ∧
    (∀ z, diagramExtensionPoints D.ξ x =
      diagramExtensionPoints (CommGroupScheme.groupHom Q.pair.d.hom) z ↔
      diagramExtensionPoints A.projection (A.coordinate x) =
        diagramExtensionPoints (CommGroupScheme.groupHom A.target.hom) z)

variable {I}

/-- The modified pair of tori with its original rational quotient.
The last conjugator acts trivially on the source torus. -/
def Change.pair (H : I.Change) (P : A.Compatible) : DiagramIntegralPair P.reference ε :=
  { Q.pair with
    h := I.m⁻¹ * Q.pair.h
    unitH := H.unitH
    d := A.target
    conjH := H.conjH
    g₀ := I.n * Q.pair.g₀
    unitC := H.unitC
    unitG := H.unitG
    c := A.source
    conjG := H.conjG
    compare := P.compare }

end DiagramIntegralWeyl

/-- A simultaneous Weyl change preserves `η`, `ν`, the unramified
condition and the diagram relations on the full geometric torus. -/
def DiagramWeylChangeStatement : Prop :=
  ∀ {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F] {D : DiagramReference F}
    {Z : DiagramCentralCocycle D} {X : Type v}
    {B : TwistedSpace (D.G.affinePoints (CommAlgCat.of F (SeparableClosure F))) X}
    {O : DiagramOrigin Z B} {ε : D.H.affinePoints (CommAlgCat.of F (SeparableClosure F))}
    {Q : DiagramUnramified O ε} (A : DiagramWeylMove Q),
    A.Compatible ∧
    (∃ (M : DiagramIntegralCover D.M) (N : DiagramIntegralCover Q.point.model),
      Nonempty (DiagramIntegralWeyl A M N)) ∧
    ∀ {M : DiagramIntegralCover D.M} {N : DiagramIntegralCover Q.point.model}
      (I : DiagramIntegralWeyl A M N), I.Change


end Langlands.Endoscopy.Weighted
