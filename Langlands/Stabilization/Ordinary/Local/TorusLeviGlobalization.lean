import Langlands.Stabilization.Ordinary.Local.FullCompletion
import Langlands.Stabilization.Ordinary.Local.TorusLeviTransport
import Langlands.GroupScheme.Torus.CocharacterFieldTransport

/-! # Recovering a global parabolic and Levi from a local pair at a full place -/

open AlgebraicGeometry CategoryTheory Langlands.GroupScheme
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.Ordinary.Local

universe u

/-- A local pair containing the marked torus determines a global cocharacter
presentation. Every geometric comparison matching the tori restricts uniquely
to the pair and identifies the properness and ellipticity tests. -/
def TorusLeviGlobalizationStatement : Prop :=
  ∀ (F E : Type u) [Field F] [NumberField F] [Field E] [NumberField E]
    [Algebra F E] [IsGalois F E] (v : FullCompletion F E)
    (G : GroupScheme (Spec (CommRingCat.of F))) (T : CommGroupScheme (Spec (CommRingCat.of F)))
    (i : T.toGrp ⟶ G), IsConnectedReductive G → IsMaximalTorus i →
    IsSplitTorus ((GroupScheme.baseChange (algebraBaseMap F E)).obj T.toGrp) →
    let L := v.v.adicCompletion F
    let b := algebraBaseMap F L
    let B := GroupScheme.baseChange b
    let U := (CommGroupScheme.baseChange b).obj T
    ∀ (H Q N : GroupScheme (Spec (CommRingCat.of L))) (j : U.toGrp ⟶ H)
      (q : Q ⟶ H) (n : N ⟶ Q) (s : U.toGrp ⟶ N),
      IsConnectedReductive H → IsMaximalTorus j → IsParabolicSubgroup q →
      IsRationalLeviSubgroup n → s ≫ n ≫ q = j →
      ∃ (ν : (Gm (Spec (CommRingCat.of F))).toGrp ⟶ T.toGrp)
        (P M : GroupScheme (Spec (CommRingCat.of F))) (p : P ⟶ G) (m : M ⟶ P) (t : T.toGrp ⟶ M),
        IsParabolicSubgroup p ∧ IsRationalLeviSubgroup m ∧ IsMaximalTorus t ∧
        PresentsTorusLevi ν i p m t ∧
        PresentsTorusLevi (T := U) (Dynamic.baseChangeCocharacter b ν) j q n s ∧
        ∀ (K : Type u) [Field K] [Algebra L K],
          let C := GroupScheme.baseChange (algebraBaseMap L K)
          ∀ e : C.obj (B.obj G) ≅ C.obj H, C.map (B.map i) ≫ e.hom = C.map j →
            (∃! w, MatchesTorusLevi
              (T := (CommGroupScheme.baseChange (algebraBaseMap L K)).obj U)
              (C.map (B.map p)) (C.map (B.map m)) (C.map (B.map t))
              (C.map q) (C.map n) (C.map s) e w) ∧
            (¬ IsIso (m ≫ p) ↔ ¬ IsIso (n ≫ q)) ∧
            ((∀ chi : (Gm (Spec (CommRingCat.of F))).toGrp ⟶ T.toGrp, IsCentral (chi ≫ t)) ↔
              ∀ chi' : (Gm (Spec (CommRingCat.of L))).toGrp ⟶ U.toGrp, IsCentral (chi' ≫ s))

end Langlands.Stabilization.Ordinary.Local
