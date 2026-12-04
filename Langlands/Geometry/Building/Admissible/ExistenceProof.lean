import Langlands.Geometry.Building.Admissible.ExistenceStatement
import Langlands.Geometry.Building.Admissible.DescentProof
import Langlands.Geometry.Building.Admissible.HenselianAdaptedExistenceProof
import Langlands.Geometry.Building.Admissible.UnramifiedAdaptedEmbeddingProof
import Langlands.Global.AdelicRestrictionSplitCentreCanonical

/-!
# Existence of admissible embeddings over a local field

This module proves `AdmissibleEmbeddingExistenceStatement` (KP Corollary 14.7.3 together with
§14.8) as `admissibleEmbeddingExistence`. It reduces the statement to the descent statement
`AdmissibleEmbeddingDescentStatement`, proved by `admissibleEmbeddingDescent`, and the existence
of adapted pairs over the maximal unramified extension, `HenselianAdaptedExistenceStatement`,
proved by `henselianAdaptedExistence`. Over `K = inertiaFixedField F`, an adapted pair lies on
the graph of an admissible map by `unramifiedAdaptedEmbedding` (KP Proposition 14.6.1).
-/

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
open Langlands.GroupScheme Langlands.GroupScheme.GaloisPointComparison
open Langlands.LocalGalois.Separable

namespace Langlands.Geometry.Building

/-- Over `K = inertiaFixedField F`, every pair of building data of base-changed groups admits an
admissible map for the base-changed closed immersion, provided adapted pairs exist over `K`:
a split component of `G_K` exists, an adapted pair exists, and the adapted pair lies on the graph
of an admissible map (KP Propositions 14.8.4 and 14.6.1). -/
theorem exists_isAdmissibleEnlargedMap_baseChange_of_henselianAdaptedExistence
    (hHens : HenselianAdaptedExistenceStatement.{u})
    (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    {G H : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom] [IsAffineHom H.X.hom]
    {e : G ⟶ H} (he : IsClosedSubgroup e)
    (C_G : MaximalUnramified.BuildingData F (baseChanged F (inertiaFixedField F) G))
    (C_H : MaximalUnramified.BuildingData F (baseChanged F (inertiaFixedField F) H)) :
    ∃ θ : C_G.EnlargedBuilding → C_H.EnlargedBuilding,
      IntegerValuationBuildingData.IsAdmissibleEnlargedMap C_G C_H
        ((GroupScheme.baseChange (algebraBaseMap F (inertiaFixedField F))).map e) θ := by
  have hf : IsClosedSubgroup
      ((GroupScheme.baseChange (algebraBaseMap F (inertiaFixedField F))).map e) :=
    IsClosedSubgroup.baseChange (algebraBaseMap F (inertiaFixedField F)) he
  have := C_G.isConnectedReductive.smooth
  have : IsAffine (baseChanged F (inertiaFixedField F) G).X.left :=
    isAffine_of_isAffineHom (baseChanged F (inertiaFixedField F) G).X.hom
  obtain ⟨A, aG, haG⟩ := exists_isSplitComponent (baseChanged F (inertiaFixedField F) G)
  obtain ⟨x, y, hxy⟩ := hHens F _ _ _ hf C_G C_H A aG haG
  obtain ⟨θ, ⟨hθ, -⟩, -⟩ := (unramifiedAdaptedEmbedding F _ _ _ hf C_G C_H A aG haG).2 x y hxy
  exact ⟨θ, hθ⟩

/-- Existence of admissible embeddings over a nonarchimedean local field from the descent
statement and the existence of adapted pairs over the maximal unramified extension. -/
theorem admissibleEmbeddingExistence_of_descent_of_henselianAdaptedExistence
    (hDesc : AdmissibleEmbeddingDescentStatement.{u})
    (hHens : HenselianAdaptedExistenceStatement.{u}) :
    AdmissibleEmbeddingExistenceStatement.{u} := by
  intro 𝔅 h𝔅 hdesc F _ _ _ _ G H _ _ hG hH e he
  exact hDesc 𝔅 h𝔅 hdesc F G H hG hH e he fun C_G C_H =>
    exists_isAdmissibleEnlargedMap_baseChange_of_henselianAdaptedExistence hHens F he C_G C_H

/-- Existence of admissible embeddings over a nonarchimedean local field from the descent
statement, using the Library proof `henselianAdaptedExistence` of the existence of adapted pairs
over the maximal unramified extension. -/
theorem admissibleEmbeddingExistence_of_descent
    (hDesc : AdmissibleEmbeddingDescentStatement.{u}) :
    AdmissibleEmbeddingExistenceStatement.{u} :=
  admissibleEmbeddingExistence_of_descent_of_henselianAdaptedExistence hDesc
    henselianAdaptedExistence

/-- **Existence of admissible embeddings** over a nonarchimedean local field (KP Corollary 14.7.3
with Proposition 14.8.4): for a valid building assignment satisfying unramified descent, every
closed immersion of connected reductive groups admits an admissible map of enlarged buildings. -/
theorem admissibleEmbeddingExistence : AdmissibleEmbeddingExistenceStatement.{u} :=
  admissibleEmbeddingExistence_of_descent admissibleEmbeddingDescent

end Langlands.Geometry.Building
