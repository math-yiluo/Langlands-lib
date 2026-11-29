import Langlands.GroupScheme.Descent.EtaleRelation
import Langlands.GroupScheme.Descent.EtaleEffectivity
import Langlands.GroupScheme.Descent.SchemeSolutionGroup
import Langlands.AlgebraicGeometry.Picard.EquivariantLineBundleComap
import Langlands.AlgebraicGeometry.Picard.PolarizedEtaleRelationEffectivityProof
import Langlands.AlgebraicGeometry.Picard.AmpleIsoProof

/-! # Effective étale descent of smooth proper groups with an ample equivariant bundle -/

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Langlands.AlgebraicGeometry.Picard

/-- A line bundle on the source of `f : X ⟶ S` whose pullback to every base change of `f`
along a map from an affine locally noetherian scheme is ample. -/
def LineBundle.IsBaseChangeAmple {X S : Scheme.{u}} (f : X ⟶ S) (L : LineBundle X) : Prop :=
  ∀ ⦃V X' : Scheme.{u}⦄ [IsAffine V] [IsLocallyNoetherian V] (c : V ⟶ S) (g : X' ⟶ X)
    (h : X' ⟶ V), IsPullback g h f c → ((LineBundle.pullback g).obj L).IsAmple

/-- Base-change ampleness is inherited by the pullback of the bundle to a base change. -/
theorem LineBundle.IsBaseChangeAmple.pullback {X S X₀ S₀ : Scheme.{u}} {f : X ⟶ S}
    {L : LineBundle X} (hL : L.IsBaseChangeAmple f) {g₀ : X₀ ⟶ X} {f₀ : X₀ ⟶ S₀}
    {c₀ : S₀ ⟶ S} (sq₀ : IsPullback g₀ f₀ f c₀) :
    ((LineBundle.pullback g₀).obj L).IsBaseChangeAmple f₀ := by
  intro V X' _ _ c g h sq
  exact (hL (c ≫ c₀) (g ≫ g₀) h (sq.paste_horiz sq₀)).of_iso
    ((LineBundle.forget _).mapIso ((LineBundle.pullbackComp g g₀).app L).symm)

end Langlands.AlgebraicGeometry.Picard

namespace Langlands.GroupScheme.Descent.Datum

open Langlands.AlgebraicGeometry Langlands.AlgebraicGeometry.Picard

variable {B S : Scheme.{u}} {p : S ⟶ B} {G : GroupScheme S} (D : Datum p G)

/-- Over an affine base and an affine cover, an equivariant line bundle with ample underlying
bundle gives a scheme solution of a datum of a smooth proper group. -/
theorem nonempty_schemeSolution_of_affine [IsAffine B] [IsAffine S] [Etale p] [Surjective p]
    [Smooth G.X.hom] [IsProper G.X.hom] (L : EquivariantLineBundle D.etaleRelation)
    (hL : L.bundle.IsAmple) : Nonempty (SchemeSolution D) := by
  obtain ⟨N, q, hsq, hrel⟩ := polarizedEtaleRelationEffectivity B S inferInstance inferInstance
    p inferInstance inferInstance D.etaleRelation G.X.hom inferInstance inferInstance
    D.relation_isPullback L hL
  exact ⟨{ obj := N, proj := q, square := hsq.flip, relation := hrel }⟩

/-- Effective descent over an affine locally noetherian base for a datum of a smooth proper
group carrying an equivariant line bundle that is ample after affine base change. The cover
is first refined to an affine one by `affineEtaleRefinement`. -/
def affineAmpleSolution [IsAffine B] [IsLocallyNoetherian B] [Etale p] [Surjective p]
    [Smooth G.X.hom] [IsProper G.X.hom] (L : EquivariantLineBundle D.etaleRelation)
    (hL : L.bundle.IsBaseChangeAmple G.X.hom) : Solution D := by
  let R := affineEtaleRefinement p
  have : IsLocallyNoetherian R.obj := LocallyOfFiniteType.isLocallyNoetherian (R.map ≫ p)
  have : Smooth ((Langlands.GroupScheme.baseChange R.map).obj G).X.hom := by
    change Smooth (pullback.snd G.X.hom R.map)
    infer_instance
  have : IsProper ((Langlands.GroupScheme.baseChange R.map).obj G).X.hom := by
    change IsProper (pullback.snd G.X.hom R.map)
    infer_instance
  let L' : EquivariantLineBundle (D.refine R.map).etaleRelation :=
    L.comap (pullback.fst G.X.hom R.map)
      (fun _ _ h => Datum.Related.reindex_fst D (R.map ≫ p) R.map (𝟙 B) (by simp) h)
  have hL' : L'.bundle.IsAmple :=
    hL R.map (pullback.fst G.X.hom R.map) (pullback.snd G.X.hom R.map)
      (IsPullback.of_hasPullback _ _)
  exact D.solutionOfRefinement R.map
    (Classical.choice (nonempty_schemeSolution_of_affine (D.refine R.map) L' hL')).solution

/-- Effective étale descent over a locally noetherian base for a datum of a smooth proper
group carrying an equivariant line bundle that is ample after affine base change: the
affine solutions over the directed affine cover of the base are glued. -/
def ampleSolution [IsLocallyNoetherian B] [Etale p] [Surjective p] [Smooth G.X.hom]
    [IsProper G.X.hom] (L : EquivariantLineBundle D.etaleRelation)
    (hL : L.bundle.IsBaseChangeAmple G.X.hom) : Solution D :=
  LocalSolutionGluing.solution D B.directedAffineCover (fun i => by
    let b := B.directedAffineCover.f i
    have : Smooth ((Langlands.GroupScheme.baseChange (pullback.fst p b)).obj G).X.hom := by
      change Smooth (pullback.snd G.X.hom (pullback.fst p b))
      infer_instance
    have : IsProper ((Langlands.GroupScheme.baseChange (pullback.fst p b)).obj G).X.hom := by
      change IsProper (pullback.snd G.X.hom (pullback.fst p b))
      infer_instance
    exact (D.baseChange b).affineAmpleSolution
      (L.comap (E' := (D.baseChange b).etaleRelation) (pullback.fst G.X.hom (pullback.fst p b))
        (fun _ _ h => Datum.Related.reindex_fst D (pullback.snd p b) (pullback.fst p b) b
          pullback.condition h))
      (hL.pullback (IsPullback.of_hasPullback G.X.hom (pullback.fst p b))))

end Langlands.GroupScheme.Descent.Datum
