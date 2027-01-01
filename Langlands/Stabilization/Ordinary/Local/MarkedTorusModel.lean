import Langlands.Stabilization.Ordinary.Local.MaximalTorusModel
import Langlands.Stabilization.Ordinary.Local.MarkedTwistCopies

/-! # A split global torus model for local marked twists -/

open AlgebraicGeometry CategoryTheory NumberField IsDedekindDomain
open Langlands.GroupScheme Langlands.GroupScheme.GaloisPointComparison Langlands.Galois
open Langlands.Stabilization.Elliptic.LocalTorusComparison Langlands.Global
open scoped CategoryTheory.MonObj NumberField.LiesOver
open scoped Langlands.Global.AdelicFunctoriality.FiniteExtension

namespace Langlands.Stabilization.Ordinary.Local

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-- The conjugacy between the global and local tori gives a comparison of
local twists, using the very same conjugation on the reference charts. -/
def MatchesMarkedTorusModel (F V K W : Type) [Field F] [Field V] [Field K] [Field W]
    [Algebra F V] [Algebra F K] [Algebra F W] [Algebra V W] [Algebra K W]
    [IsScalarTower F V W] [IsScalarTower F K W] [CharZero V] [CharZero W]
    {G A : GroupScheme (Spec (CommRingCat.of F))} (q : G ⟶ A)
    {S : CommGroupScheme (Spec (CommRingCat.of F))} (i : S.toGrp ⟶ G)
    {T : CommGroupScheme (Spec (CommRingCat.of V))} (j : T.toGrp ⟶ baseChanged F V G)
    (a : baseChanged F V S.toGrp ≅ T.toGrp) (g : Over.mk (𝟙 _) ⟶ (baseChanged F V G).X)
    (X : MarkedLocalTwist V ((GroupScheme.baseChange (baseMap F V)).map q) j)
    (Y : MarkedLocalTwist W (T := atField K W (atField F K S))
      ((GroupScheme.baseChange (baseMap K W)).map ((GroupScheme.baseChange (baseMap F K)).map q))
      ((GroupScheme.baseChange (baseMap K W)).map ((GroupScheme.baseChange (baseMap F K)).map i))) : Prop :=
  let C := GroupScheme.baseChange (baseMap V W)
  let Z := GroupScheme.baseChange (baseMap W (AlgebraicClosure W))
  let t := (copiedGroupIso F V K W S.toGrp).symm ≪≫ C.mapIso a
  let u := (C.mapIso ((baseChanged F V G).innerIso g)).symm ≪≫ copiedGroupIso F V K W G
  ∃ (emb : AlgebraicClosure V →ₐ[V] AlgebraicClosure W) (f : C.obj X.J ≅ Y.J),
    t.hom ≫ C.map X.k ≫ f.hom = Y.k ∧
    Z.map f.hom ≫ Y.l.hom = (extendTwistChart emb X.l).hom ≫ Z.map u.hom ∧
    (X.b.val = 1 → Y.b.val = 1)

/-- Model a local reference torus by a global one, split after a change of
global fields preserving the two completions. Transport any marked local
twist to the new reference marking over the copied field. -/
def MarkedTorusModelStatement : Prop :=
  ∀ (F E : Type) [Field F] [Field E] [NumberField F] [NumberField E]
    [Algebra F E] [IsGalois F E] (P : FullCompletion F E)
    (G A : GroupScheme (Spec (CommRingCat.of F))) (q : G ⟶ A), IsAdjointQuotient q →
    letI : P.w.1.asIdeal.LiesOver P.v.asIdeal := P.w.2
    let V := P.v.adicCompletion F
    let B := GroupScheme.baseChange (baseMap F V)
    ∀ (T : CommGroupScheme (Spec (CommRingCat.of V))) (j : T.toGrp ⟶ B.obj G),
      IsMaximalTorus j → IsSplitTorus (baseChanged V (P.w.1.adicCompletion E) T.toGrp) →
      ∃ (S : CommGroupScheme (Spec (CommRingCat.of F))) (i : S.toGrp ⟶ G)
        (a : B.obj S.toGrp ≅ T.toGrp) (g : Over.mk (𝟙 _) ⟶ (B.obj G).X),
        IsMaximalTorus i ∧ B.map i ≫ ((B.obj G).innerIso g).hom = a.hom ≫ j ∧
        ∃ (K : Type) (_ : Field K) (_ : NumberField K) (_ : Algebra F K)
          (L : Type) (_ : Field L) (_ : NumberField L) (_ : Algebra F L) (_ : Algebra K L)
          (_ : Algebra E L) (_ : IsScalarTower F K L) (_ : IsScalarTower F E L) (_ : IsGalois K L),
          let D := GroupScheme.baseChange (baseMap F K)
          let SK := atField F K S
          IntermediateField.adjoin K (Set.range (algebraMap E L)) = ⊤ ∧
          Module.finrank K L = Module.finrank F E ∧
          IsAdjointQuotient (D.map q) ∧ (IsQuasiSplit G → IsQuasiSplit (D.obj G)) ∧
          IsMaximalTorus (T := SK) (D.map i) ∧ IsSplitTorus (atField K L SK).toGrp ∧
          ∃ Q : FullCompletion K L, P.IsCopy Q ∧ ∃ _ : Q.v.asIdeal.LiesOver P.v.asIdeal,
            let W := Q.v.adicCompletion K
            let C := GroupScheme.baseChange (baseMap K W)
            ∀ X : MarkedLocalTwist V (B.map q) j, IsConnectedReductive X.J →
              ∃ Y : MarkedLocalTwist W (T := atField K W SK) (C.map (D.map q)) (C.map (D.map i)),
                IsConnectedReductive Y.J ∧
                MatchesMarkedTorusModel F (P.v.adicCompletion F) K (Q.v.adicCompletion K) q i j a g X Y

end Langlands.Stabilization.Ordinary.Local
