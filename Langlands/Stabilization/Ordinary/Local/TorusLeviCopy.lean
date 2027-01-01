import Langlands.Stabilization.Ordinary.Local.MarkedTwistCopies
import Langlands.Stabilization.Ordinary.Local.TorusLeviTransport

/-! # Comparing Levi pairs at a copied completion -/

open AlgebraicGeometry CategoryTheory Langlands.GroupScheme
open Langlands.Stabilization.Elliptic.LocalTorusComparison
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.Ordinary.Local

/-- Two presentations obtained from one cocharacter through different fields
match uniquely over a common extension whenever the ambient map matches the tori.
The last implication specializes to the cocharacter descent at a full copy. -/
def TorusLeviCopyStatement : Prop :=
  ∀ (F V K W : Type) [Field F] [Field V] [Field K] [Field W]
    [Algebra F V] [Algebra F K] [Algebra F W] [Algebra V W] [Algebra K W]
    [IsScalarTower F V W] [IsScalarTower F K W]
    (T : CommGroupScheme (Spec (CommRingCat.of F))) (ν : (Gm (Spec (CommRingCat.of F))).toGrp ⟶ T.toGrp),
    let TK := atField F K T
    let TV := atField F V T
    let B := GroupScheme.baseChange (algebraBaseMap K W)
    let C := GroupScheme.baseChange (algebraBaseMap V W)
    let u := copiedGroupIso F V K W T.toGrp
    Dynamic.baseChangeCocharacter (algebraBaseMap K W)
        (Dynamic.baseChangeCocharacter (algebraBaseMap F K) ν) ≫ u.inv =
      Dynamic.baseChangeCocharacter (algebraBaseMap V W)
        (Dynamic.baseChangeCocharacter (algebraBaseMap F V) ν) ∧
    ∀ (H P M : GroupScheme (Spec (CommRingCat.of K))) (j : TK.toGrp ⟶ H)
      (p : P ⟶ H) (m : M ⟶ P) (t : TK.toGrp ⟶ M),
      PresentsTorusLevi (Dynamic.baseChangeCocharacter (algebraBaseMap F K) ν) j p m t →
      ∀ (J Q N : GroupScheme (Spec (CommRingCat.of V))) (k : TV.toGrp ⟶ J)
        (q : Q ⟶ J) (n : N ⟶ Q) (s : TV.toGrp ⟶ N),
        PresentsTorusLevi (Dynamic.baseChangeCocharacter (algebraBaseMap F V) ν) k q n s →
        ∀ f : B.obj H ≅ C.obj J, B.map j ≫ f.hom = u.inv ≫ C.map k →
          (∃! w, MatchesTorusLevi (T := atField K W TK) (B.map p) (B.map m) (B.map t)
            (C.map q) (C.map n) (u.inv ≫ C.map s) f w) ∧
          (¬ IsIso (m ≫ p) ↔ ¬ IsIso (n ≫ q)) ∧
          (Function.Bijective (algebraMap V W) →
            Function.Surjective (Dynamic.baseChangeCocharacter (algebraBaseMap K W) (G := TK.toGrp)) →
            ((∀ χ : (Gm (Spec (CommRingCat.of K))).toGrp ⟶ TK.toGrp, IsCentral (χ ≫ t)) ↔
              ∀ ψ : (Gm (Spec (CommRingCat.of V))).toGrp ⟶ TV.toGrp, IsCentral (ψ ≫ s)))

end Langlands.Stabilization.Ordinary.Local
