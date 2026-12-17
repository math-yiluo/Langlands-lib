import Langlands.Ngo.Counting.GeometricCompact

/-! # Compact supports under a change of geometric field by isomorphism -/

open CategoryTheory AlgebraicGeometry

namespace Langlands.Ngo.Counting

universe u

/-- An isomorphism of geometric schemes over an isomorphism of their fields
identifies cohomology with compact supports and intertwines proper pullbacks. -/
def CompactConjugacyStatement : Prop :=
  ∀ (ℓ : ℕ) [Fact ℓ.Prime] (K L : Type u) [Field K] [Field L]
    [IsSepClosed K] [IsSepClosed L]
    [Fact (ringChar K).Prime] [Fact (ringChar K ≠ ℓ)]
    [Fact (ringChar L).Prime] [Fact (ringChar L ≠ ℓ)]
    (s : K ≃+* L)
    (X : Over (Spec (.of K))) [LocallyOfFiniteType X.hom] [QuasiCompact X.hom]
    [IsSeparated X.hom]
    (Y : Over (Spec (.of L))) [LocallyOfFiniteType Y.hom] [QuasiCompact Y.hom]
    [IsSeparated Y.hom] (e : Y.left ≅ X.left),
    e.hom ≫ X.hom = Y.hom ≫ Spec.map (CommRingCat.ofHom s.toRingHom) →
    ∀ i : ℤ, ∃ t : compactGroup ℓ X i ≃ₗ[PadicAlgCl ℓ] compactGroup ℓ Y i,
      ∀ (f : X ⟶ X) (g : Y ⟶ Y) [IsProper f.left] [IsProper g.left],
        g.left ≫ e.hom = e.hom ≫ f.left →
        ∀ v, t (compactMap ℓ i f v) = compactMap ℓ i g (t v)

end Langlands.Ngo.Counting
