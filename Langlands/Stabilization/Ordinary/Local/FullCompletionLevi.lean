import Langlands.Stabilization.Ordinary.Local.FullCompletion
import Langlands.GroupScheme.Torus.CocharacterFieldTransport
import Langlands.GroupScheme.Dynamic.BaseChange

/-! # Cocharacters, ellipticity and properness at a full finite place -/

open AlgebraicGeometry CategoryTheory Langlands.GroupScheme
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.Ordinary.Local

universe u

/-- At a full place in a splitting extension, every local cocharacter descends
uniquely. Properness and the centrality test for ellipticity agree for chains
matched over a further extension of the completion. -/
def FullCompletionLeviStatement : Prop :=
  ∀ (F E : Type u) [Field F] [NumberField F] [Field E] [NumberField E]
    [Algebra F E] [IsGalois F E] (P : FullCompletion F E)
    (T : CommGroupScheme (Spec (CommRingCat.of F))), IsTorus T.toGrp →
    IsSplitTorus ((GroupScheme.baseChange (algebraBaseMap F E)).obj T.toGrp) →
    let L := P.v.adicCompletion F
    let b := algebraBaseMap F L
    let B := GroupScheme.baseChange b
    Function.Bijective (Dynamic.baseChangeCocharacter b (G := T.toGrp)) ∧
    ∀ (M G : GroupScheme (Spec (CommRingCat.of F))) (i : T.toGrp ⟶ M) (m : M ⟶ G)
      (N H : GroupScheme (Spec (CommRingCat.of L))) (j : B.obj T.toGrp ⟶ N) (n : N ⟶ H)
      (K : Type u) [Field K] [Algebra L K],
      let C := GroupScheme.baseChange (algebraBaseMap L K)
      ∀ (c : C.obj (B.obj M) ≅ C.obj N) (e : C.obj (B.obj G) ≅ C.obj H),
        C.map (B.map i) ≫ c.hom = C.map j → C.map (B.map m) ≫ e.hom = c.hom ≫ C.map n →
        (¬ IsIso m ↔ ¬ IsIso n) ∧
        ((∀ ν : (Gm (Spec (CommRingCat.of F))).toGrp ⟶ T.toGrp, IsCentral (ν ≫ i)) ↔
          ∀ ν' : (Gm (Spec (CommRingCat.of L))).toGrp ⟶ B.obj T.toGrp, IsCentral (ν' ≫ j))

end Langlands.Stabilization.Ordinary.Local
