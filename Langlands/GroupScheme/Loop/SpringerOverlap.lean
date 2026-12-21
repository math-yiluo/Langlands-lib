import Langlands.GroupScheme.Loop.SpringerPicardAction
import Langlands.GroupScheme.OrbitGerbe
import Langlands.AlgebraicGeometry.IndSchemePresentation.StageBound

/-! # Bounded overlap of local Picard translates -/

universe u v
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj CategoryTheory.Obj

namespace Langlands.GroupScheme.Loop

/-- The Picard elements whose translates of a bounded set meet a second
bounded set are bounded. Only finitely many members of any family in
distinct components can do so. -/
def SpringerOverlapStatement : Prop :=
  ∀ (K : Type u) [Field K] [IsAlgClosed K]
    {J G : GroupScheme (Spec (CommRingCat.of (PowerSeries K)))}
    {D : SpringerDatum (k := CommRingCat.of K) G}
    {C : Over (Spec (CommRingCat.of (PowerSeries K)))} {χ : D.V ⟶ C}
    (s : D.CentralizerFamily J χ),
    @FppfTorsor.IsOrbitStabilizer _ _ _ _ D.action s.hom D.gamma →
    ∀ [IsSeparated C.hom] [IsSeparated D.V.hom]
      [Smooth J.X.hom] [IsAffineHom J.X.hom] [IsCommMonObj J.X]
      [Smooth G.X.hom] [IsAffineHom G.X.hom]
      (P : IndSchemePresentation (k := CommRingCat.of K) (grassmannian J))
      (M : IndSchemePresentation (k := CommRingCat.of K) D.fibre.toFunctor),
      P.FiniteType → M.FiniteType →
      let A := CommAlgCat.of K K
      letI := P.geometricTopology
      ∀ (T U : Set (D.fibre.toFunctor.obj A)),
        (∃ n, T ⊆ M.stageRange n) → (∃ n, U ⊆ M.stageRange n) →
        let W : Set ((grassmannian (k := CommRingCat.of K) J).obj A) :=
          {p | ∃ z ∈ T, ((s.functorAction Set.univ).action A).smul p z ∈ U}
        (∃ n, W ⊆ P.stageRange n) ∧
        ∀ (Λ : Type v) (l : Λ → (grassmannian (k := CommRingCat.of K) J).obj A),
          (∀ i j, l j ∈ connectedComponent (l i) → j = i) → (l ⁻¹' W).Finite

end Langlands.GroupScheme.Loop
