import Langlands.Stabilization.Ordinary.Local.TorusLeviCopy
import Langlands.Stabilization.Ordinary.Local.TorusLeviInner

/-! # A copy respecting the Levi pair and the inner class of the chart -/

open AlgebraicGeometry CategoryTheory Langlands.GroupScheme
open Langlands.GroupScheme.GaloisPointComparison Langlands.Galois Langlands.Endoscopy
open Langlands.Stabilization.Elliptic.LocalTorusComparison
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.Ordinary.Local

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-- One comparison over the copied field, preserving the marked chains and
identifying the two charts up to conjugation by a point of the marked torus. -/
def MatchesMarkedLeviCopy (F V K W : Type) [Field F] [Field V] [Field K] [Field W]
    [Algebra F V] [Algebra F K] [Algebra F W] [Algebra V W] [Algebra K W]
    [IsScalarTower F V W] [IsScalarTower F K W] [CharZero V] [CharZero W]
    {G A : GroupScheme (Spec (CommRingCat.of F))} {T : CommGroupScheme (Spec (CommRingCat.of F))}
    (q : G ⟶ A) (i : T.toGrp ⟶ G)
    (X : MarkedLocalTwist V (T := atField F V T) ((GroupScheme.baseChange (baseMap F V)).map q)
      ((GroupScheme.baseChange (baseMap F V)).map i))
    {H P M : GroupScheme (Spec (CommRingCat.of K))} (j : (atField F K T).toGrp ⟶ H)
    (p : P ⟶ H) (m : M ⟶ P) (t : (atField F K T).toGrp ⟶ M)
    {Q N : GroupScheme (Spec (CommRingCat.of V))}
    (r : Q ⟶ X.J) (n : N ⟶ Q) (s : (atField F V T).toGrp ⟶ N)
    (e : baseChanged W (AlgebraicClosure W) (baseChanged K W H) ≅
      baseChanged W (AlgebraicClosure W) (baseChanged K W (baseChanged F K G))) : Prop :=
  let D := GroupScheme.baseChange (baseMap F K)
  let B := GroupScheme.baseChange (baseMap K W)
  let C := GroupScheme.baseChange (baseMap V W)
  let R := CommAlgCat.of W (AlgebraicClosure W)
  let u := copiedGroupIso F V K W T.toGrp
  let TW := atField K W (atField F K T)
  ∃ (emb : AlgebraicClosure V →ₐ[V] AlgebraicClosure W) (f : B.obj H ≅ C.obj X.J)
    (x : affinePoints TW.toGrp R),
    B.map j ≫ f.hom = u.inv ≫ C.map X.k ∧
    (∃! w, MatchesTorusLevi (T := TW) (B.map p) (B.map m) (B.map t)
      (C.map r) (C.map n) (u.inv ≫ C.map s) f w) ∧
    let z := affinePointsTarget TW.toGrp (B.map (D.map i)) R x
    ∀ y : (B.obj H).affinePoints R,
      twistChart W _ (extendTwistChart emb X.l ≪≫
        (GroupScheme.baseChange (baseMap W (AlgebraicClosure W))).mapIso (copiedGroupIso F V K W G))
        ((B.obj H).affinePointsTarget f.hom R y) = z * twistChart W _ e y * z⁻¹

/-- A marked copy with compatible charts identifies the Levi pairs presented by one
cocharacter. The chart discrepancy is conjugation by a torus point. -/
def MarkedLeviCopyStatement : Prop :=
  ∀ (F V K W : Type) [Field F] [Field V] [Field K] [Field W]
    [Algebra F V] [Algebra F K] [Algebra F W] [Algebra V W] [Algebra K W]
    [IsScalarTower F V W] [IsScalarTower F K W] [CharZero V] [CharZero W]
    (G A : GroupScheme (Spec (CommRingCat.of F))) (T : CommGroupScheme (Spec (CommRingCat.of F)))
    (q : G ⟶ A) (i : T.toGrp ⟶ G) (ν : (Gm (Spec (CommRingCat.of F))).toGrp ⟶ T.toGrp),
    let D := GroupScheme.baseChange (baseMap F K)
    let B := GroupScheme.baseChange (baseMap K W)
    let Z := GroupScheme.baseChange (baseMap W (AlgebraicClosure W))
    let TK := atField F K T
    let TV := atField F V T
    IsMaximalTorus (T := atField K W TK) (B.map (D.map i)) →
    ∀ (X : MarkedLocalTwist V (T := TV) ((GroupScheme.baseChange (baseMap F V)).map q)
      ((GroupScheme.baseChange (baseMap F V)).map i)), IsConnectedReductive X.J →
    ∀ (H P M : GroupScheme (Spec (CommRingCat.of K))) (j : TK.toGrp ⟶ H)
      (p : P ⟶ H) (m : M ⟶ P) (t : TK.toGrp ⟶ M),
      PresentsTorusLevi (Dynamic.baseChangeCocharacter (algebraBaseMap F K) ν) j p m t →
    ∀ (Q N : GroupScheme (Spec (CommRingCat.of V))) (r : Q ⟶ X.J) (n : N ⟶ Q) (s : TV.toGrp ⟶ N),
      PresentsTorusLevi (Dynamic.baseChangeCocharacter (algebraBaseMap F V) ν) X.k r n s →
    ∀ e : Z.obj (B.obj H) ≅ Z.obj (B.obj (D.obj G)), Z.map (B.map j) ≫ e.hom = Z.map (B.map (D.map i)) →
      MatchesMarkedTwistCopy F V K W q i X j e →
      MatchesMarkedLeviCopy F V K W q i X j p m t r n s e ∧
      (¬ IsIso (m ≫ p) ↔ ¬ IsIso (n ≫ r)) ∧
      (Function.Bijective (algebraMap V W) →
        Function.Surjective (Dynamic.baseChangeCocharacter (algebraBaseMap K W) (G := TK.toGrp)) →
        ((∀ χ : (Gm (Spec (CommRingCat.of K))).toGrp ⟶ TK.toGrp, IsCentral (χ ≫ t)) ↔
          ∀ ψ : (Gm (Spec (CommRingCat.of V))).toGrp ⟶ TV.toGrp, IsCentral (ψ ≫ s)))

end Langlands.Stabilization.Ordinary.Local
