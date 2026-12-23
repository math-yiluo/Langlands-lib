import Langlands.Ngo.Local.SpringerLatticeApplication
import Langlands.AlgebraicGeometry.AlgebraicSpace.StructuralAtlasGeometry

/-! # The algebraic space of orbits on the reduced affine Springer fibre -/

universe u

open CategoryTheory AlgebraicGeometry Opposite
open Langlands.GroupScheme Langlands.GroupScheme.Loop
open Langlands.AlgebraicGeometry.AlgebraicSpace

namespace Langlands.Ngo.Local

set_option maxHeartbeats 2000000 in
/-- For each lift of the free component quotient the fppf sheaf of orbits
is an algebraic space. The reduction is an étale atlas and the geometric
points of a single stage already cover the geometric points of the quotient. -/
def SpringerQuotientSpaceStatement : Prop :=
  ∀ {k K : Type u} [Field k] [Finite k] [Field K] [Algebra k K]
    [Algebra.IsAlgebraic k K] [IsAlgClosed K]
    {G : GroupScheme (Spec (CommRingCat.of k))} [IsAffineHom G.X.hom]
    {p : SplitPinning G} {b : SchemeAction G (Lie.vectorScheme G)}
    {χ : Lie.vectorScheme G ⟶ toralBase k p.rootDatum}
    {ε : toralBase k p.rootDatum ⟶ Lie.vectorScheme G}
    (c : SpringerComparison p b χ ε), GoodCharacteristic k p.base →
    ∀ a : DiscParameter K p, GenericRegular p a →
    let A := CommAlgCat.of K K
    let S := Spec (CommRingCat.of K)
    let T₀ := (algSpec (CommRingCat.of K)).obj (op A)
    let F := (affineSpringer p b ε a).toFunctor
    let H := c.picard a ⋙ forget CommGrpCat
    ∀ (P : IndSchemePresentation H) (M : IndSchemePresentation F), P.FiniteType →
      M.FiniteType → ∀ (Λ : Type u) [CommGroup Λ] [Group.FG Λ] [IsMulTorsionFree Λ]
      (l : Λ →* (c.picard a).obj A), c.IsComponentLift a l P →
      Nonempty M.Reduction ∧ ∀ R : M.Reduction,
        Nonempty (c.ReducedLatticeAction a l R) ∧ ∀ B : c.ReducedLatticeAction a l R,
          let Q := B.action.quotientSheaf
          let π := B.action.quotientMap
          (∀ (T : Over S) (x : T ⟶ R.X),
            Function.Injective (fun d : T ⟶ B.D.X => B.action.act d x)) ∧
          IsFppfActionQuotient B.action π ∧
          (∃ h : IsAlgebraicSpace S Q, LocallyOfFiniteTypeOverBase ⟨Q, h⟩) ∧
          IsEtale π.hom ∧ IsSurjective π.hom ∧
          (∀ (T : Over S) (x y : T ⟶ R.X),
            π.hom.app (op T) ⟨x⟩ = π.hom.app (op T) ⟨y⟩ ↔
              ∃! d : T ⟶ B.D.X, B.action.act d x = y) ∧
          ∃ q : F.obj A → Q.obj.obj (op T₀),
            (∀ x : T₀ ⟶ R.X, q (R.points A x) = π.hom.app (op T₀) ⟨x⟩) ∧
            (∀ x y, q x = q y ↔ ∃! i, ((c.action a).action A).smul (l i) x = y) ∧
            ∃ n, Set.SurjOn q (M.stageRange n) Set.univ

end Langlands.Ngo.Local
