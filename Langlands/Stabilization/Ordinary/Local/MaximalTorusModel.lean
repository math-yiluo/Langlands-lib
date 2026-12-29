import Langlands.Stabilization.Ordinary.Local.FullPlaceCopies
import Langlands.GroupScheme.InnerAutomorphism
import Langlands.GroupScheme.Torus.MaximalBaseChangeReflection
import Langlands.GroupScheme.Torus.LatticeGalois
import Langlands.GroupScheme.Torus.SplittingDescentHelpers
import Langlands.GroupScheme.Reductive.FieldExtensionProof

/-! # Global maximal tori with compatible prescribed local copies -/

open CategoryTheory AlgebraicGeometry Langlands.GroupScheme Langlands.Global
open scoped CategoryTheory.MonObj NumberField.LiesOver
open scoped Langlands.Global.AdelicFunctoriality.FiniteExtension

namespace Langlands.Stabilization.Ordinary.Local

universe u

/-- The global inclusion at `t` is conjugate to the given inclusion at `v`
after the canonical comparison of direct and iterated scalar extension. -/
def TorusConjugateAt {F K : Type u} [Field F] [Field K] [NumberField F] [NumberField K]
    [Algebra F K] (v : FinitePlace F) (t : FinitePlace K)
    {G : GroupScheme (Spec (CommRingCat.of F))} {S : CommGroupScheme (Spec (CommRingCat.of F))}
    (i : S.toGrp ⟶ G) {T : CommGroupScheme (Spec (CommRingCat.of (v.adicCompletion F)))}
    (j : T.toGrp ⟶ (GroupScheme.baseChange (algebraBaseMap F (v.adicCompletion F))).obj G) : Prop :=
  ∃ (_ : t.asIdeal.LiesOver v.asIdeal),
    let B := GroupScheme.baseChange (algebraBaseMap F (t.adicCompletion K))
    let C := GroupScheme.baseChange (algebraBaseMap (v.adicCompletion F) (t.adicCompletion K))
    let H := C.obj ((GroupScheme.baseChange (algebraBaseMap F (v.adicCompletion F))).obj G)
    let e := baseChangeFieldTowerIso F (v.adicCompletion F) (t.adicCompletion K) G
    ∃ (a : B.obj S.toGrp ≅ C.obj T.toGrp) (g : Over.mk (𝟙 _) ⟶ H.X),
      B.map i ≫ e.hom ≫ (H.innerIso g).hom = a.hom ≫ C.map j

/-- A global maximal torus realizes the prescribed local conjugacy class and
has a splitting model with arbitrarily many compatible copies of the local data. -/
def MaximalTorusModelStatement : Prop :=
  ∀ (F E : Type u) [Field F] [Field E] [NumberField F] [NumberField E]
    [Algebra F E] [IsGalois F E] (P : FullCompletion F E)
    (G : GroupScheme (Spec (CommRingCat.of F))), IsConnectedReductive G →
    letI : P.w.1.asIdeal.LiesOver P.v.asIdeal := P.w.2
    let b := algebraBaseMap F (P.v.adicCompletion F)
    ∀ (T : CommGroupScheme (Spec (CommRingCat.of (P.v.adicCompletion F))))
      (j : T.toGrp ⟶ (GroupScheme.baseChange b).obj G), IsMaximalTorus (T := T) j →
      IsSplitTorus ((GroupScheme.baseChange
        (algebraBaseMap (P.v.adicCompletion F) (P.w.1.adicCompletion E))).obj T.toGrp) →
      ∃ (S : CommGroupScheme (Spec (CommRingCat.of F))) (i : S.toGrp ⟶ G),
        IsMaximalTorus (T := S) i ∧
        (∃ (a : (GroupScheme.baseChange b).obj S.toGrp ≅ T.toGrp)
          (g : Over.mk (𝟙 _) ⟶ ((GroupScheme.baseChange b).obj G).X),
          (GroupScheme.baseChange b).map i ≫ (((GroupScheme.baseChange b).obj G).innerIso g).hom =
            a.hom ≫ j) ∧
        ∀ n : ℕ,
          ∃ (K : Type u) (_ : Field K) (_ : NumberField K) (_ : Algebra F K)
            (L : Type u) (_ : Field L) (_ : NumberField L) (_ : Algebra F L) (_ : Algebra K L)
            (_ : Algebra E L) (_ : IsScalarTower F K L) (_ : IsScalarTower F E L) (_ : IsGalois K L),
            IntermediateField.adjoin K (Set.range (algebraMap E L)) = ⊤ ∧
            Module.finrank K L = Module.finrank F E ∧
            IsMaximalTorus (T := (CommGroupScheme.baseChange (algebraBaseMap F K)).obj S)
              ((GroupScheme.baseChange (algebraBaseMap F K)).map i) ∧
            IsSplitTorus ((CommGroupScheme.baseChange (algebraBaseMap F L)).obj S).toGrp ∧
            (∃ e : (L ≃ₐ[K] L) ≃* (E ≃ₐ[F] E),
              ∀ g x, algebraMap E L (e g x) = g (algebraMap E L x)) ∧
            ∃ Q : Fin (n + 1) → FullCompletion K L,
              Function.Injective (fun i => (Q i).v) ∧
              (∀ i, P.IsCopy (Q i)) ∧
              (∀ k, TorusConjugateAt P.v (Q k).v i j) ∧
              ∀ i j, ∃ f : (Q i).w.1.adicCompletion L ≃+* (Q j).w.1.adicCompletion L,
                (Q i).Compatible (Q j) f ∧
                ∀ x : E, f (algebraMap L ((Q i).w.1.adicCompletion L) (algebraMap E L x)) =
                  algebraMap L ((Q j).w.1.adicCompletion L) (algebraMap E L x)

end Langlands.Stabilization.Ordinary.Local
