import Langlands.Correspondence.Laumon.SectionCoincidenceClass

noncomputable section

universe u

open CategoryTheory Limits MonoidalCategory AlgebraicGeometry
open AlgebraicGeometry.ProEtale AlgebraicGeometry.ProEtale.CondensedRing
open scoped AlgebraicGeometry.ProEtale

attribute [-instance] CategoryTheory.sfbRegularAbMonoidal
attribute [-instance] WeilConjectures.CompletedCoefficientPushforward.hasDerived

namespace Langlands.Henniart.Laumon

variable {ℓ : ℕ} [Fact ℓ.Prime] {k : Type u} [Field k] [Fact (ringChar k).Prime]
  [Fact (ringChar k ≠ ℓ)] {S X D : Over (Spec (.of k))}
  [LocallyOfFiniteType S.hom] [QuasiCompact S.hom] [IsSeparated S.hom]
  [LocallyOfFiniteType X.hom] [QuasiCompact X.hom] [IsSeparated X.hom]
  [LocallyOfFiniteType D.hom] [QuasiCompact D.hom] [IsSeparated D.hom]
  {σ τ : S ⟶ X} {i₁ i₂ : D ⟶ S}

/-- The exchange from ordinary pullback of exceptional pullback to exceptional pullback
of ordinary pullback is natural in the coefficient complex. -/
lemma coincidenceRestriction_naturality (sq : IsPullback i₁ i₂ σ τ)
    {M N : Dᵇc(X.left)⟦Profinite.padicAlgClRingObj ℓ⟧} (f : M ⟶ N) :
    (boundedConstructibleUpperStar _ ℓ i₁).map ((boundedConstructibleUpperShriek ℓ σ).map f) ≫
        coincidenceRestriction sq N =
      coincidenceRestriction sq M ≫
        (boundedConstructibleUpperShriek ℓ i₂).map ((boundedConstructibleUpperStar _ ℓ τ).map f) := by
  unfold coincidenceRestriction
  rw [← Adjunction.homEquiv_naturality_left_symm, ← Adjunction.homEquiv_naturality_right_symm]
  congr 1
  have h1 := (boundedConstructibleUpperStarLowerStarAdjunction ℓ τ).unit.naturality f
  have h2 := (coincidenceUpperShriekLowerStarIso sq).hom.naturality
    ((boundedConstructibleUpperStar _ ℓ τ).map f)
  simp only [Functor.comp_map, Functor.id_map, Functor.comp_obj, Functor.id_obj] at h1 h2
  simp only [Iso.app_hom, Category.assoc]
  rw [← Functor.map_comp_assoc, h1, Functor.map_comp_assoc, h2]

end Langlands.Henniart.Laumon
