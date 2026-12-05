import Langlands.Geometry.Building.Admissible.CompositionProof
import Langlands.Geometry.Building.Admissible.ExistenceProof
import Langlands.Geometry.Building.Admissible.HomomorphismStatement
import Langlands.Geometry.Building.Admissible.QuotientProof

/-!
# Admissible maps for homomorphisms satisfying the lift condition

This module proves `Langlands.Geometry.Building.AdmissibleHomomorphismStatement` as
`admissibleHomomorphism`, by reduction to the existence of admissible embeddings,
`AdmissibleEmbeddingExistenceStatement`, proved by `admissibleEmbeddingExistence`.

* `Langlands.GroupScheme.IsLiftOfImage.quotient`: lift data for `f = q ≫ j` give lift data for
  the quotient part `q`, so `q` satisfies the lift condition too.
* `admissibleHomomorphism_of_embeddingExistence`: the reduction.
* `admissibleHomomorphism`: the statement.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
open Langlands.GroupScheme

namespace Langlands.GroupScheme

variable {k : Type u} [Field k]

/-- If `(q, j, dG, πG, dI, πI, f')` are the data of the lift condition for `f = q ≫ j`, then
`(q, 𝟙 I, dG, πG, dI, πI, f')` are data of the lift condition for `q`, with the same lift
`f'`. -/
theorem IsLiftOfImage.quotient {G H I Gder Gsc Ider Isc : GroupScheme (Spec (CommRingCat.of k))}
    {f : G ⟶ H} {q : G ⟶ I} {j : I ⟶ H} {dG : Gder ⟶ G} {πG : Gsc ⟶ Gder} {dI : Ider ⟶ I}
    {πI : Isc ⟶ Ider} {f' : Gsc ⟶ Isc} (hl : IsLiftOfImage f q j dG πG dI πI f') :
    IsLiftOfImage q q (𝟙 I) dG πG dI πI f' where
  comp_eq := Category.comp_id q
  isQuotientHom := hl.isQuotientHom
  isClosedSubgroup := IsClosedSubgroup.of_iso (Iso.refl I)
  cover_source := hl.cover_source
  cover_image := hl.cover_image
  lift_comp := hl.lift_comp

end Langlands.GroupScheme

namespace Langlands.Geometry.Building

open ValuationBuildingData

/-- KP Chapter 14 (p.492), reduction to closed immersions: if every closed immersion of
connected reductive groups admits an admissible map of enlarged buildings, then so does every
homomorphism satisfying the lift condition. Factor `f = q ≫ j` with `q` a quotient map and `j`
a closed immersion, take the admissible enlarged map of KP Proposition 14.1.1 for `q`, an
admissible embedding for `j`, and compose (KP Fact 14.0.2). -/
theorem admissibleHomomorphism_of_embeddingExistence
    (hexist : AdmissibleEmbeddingExistenceStatement.{u}) :
    AdmissibleHomomorphismStatement.{u} := by
  intro 𝔅 hvalid hdescent F _ _ _ _ G H _ _ hG hH f hlift
  obtain ⟨I, Gder, Gsc, Ider, Isc, q, j, dG, πG, dI, πI, f', hl, hcond⟩ := hlift
  have hqlift : SatisfiesLiftCondition q :=
    ⟨I, Gder, Gsc, Ider, Isc, q, 𝟙 I, dG, πG, dI, πI, f', hl.quotient, hcond⟩
  have hI : IsConnectedReductive I := hl.cover_image.isConnectedReductive
  have : IsAffineHom I.X.hom := hI.isAffineHom
  obtain ⟨Φ, -, -, -, hΦ, -⟩ :=
    admissibleQuotient 𝔅 hvalid F G I hG hI q hl.isQuotientHom hqlift
  obtain ⟨θ, hθ⟩ := hexist 𝔅 hvalid hdescent F I H hI hH j hl.isClosedSubgroup
  refine ⟨θ ∘ fun z => (Φ z.1, centralFactorMap q z.2), ?_⟩
  rw [← hl.comp_eq]
  exact hΦ.comp hθ

/-- **Admissible maps for homomorphisms satisfying the lift condition** (KP Chapter 14,
p.492): for a valid building assignment satisfying unramified descent, every homomorphism of
connected reductive groups over a nonarchimedean local field satisfying the lift condition
admits an admissible map of enlarged buildings. -/
theorem admissibleHomomorphism : AdmissibleHomomorphismStatement.{u} :=
  admissibleHomomorphism_of_embeddingExistence admissibleEmbeddingExistence

end Langlands.Geometry.Building
