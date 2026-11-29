import Langlands.Correspondence.Laumon.FourierRealization

/-!
# Full faithfulness of Weil realization and its compatibility with Tate twists

For a finite field `k`, a prime `ℓ ≠ char k` and a separated `k`-scheme `X` of finite type,
this module states that the Weil realization `weilRealization k ℓ X` of bounded constructible
`ℚ̄_ℓ`-complexes on `X` is fully faithful, and that it carries the arithmetic Tate twist
`K ↦ K ⊗ ℚ̄_ℓ(d)` to the Tate twist of Weil complexes, for every integer `d`. Full faithfulness
comes from the exact sequences of BBD (5.1.2.5), printed p. 124, for derived `Hom` groups of
complexes on `X` and their geometric fibres, together with the same sequences for Weil
complexes. The statements are not proved here.
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory AlgebraicGeometry
open AlgebraicGeometry.ProEtale AlgebraicGeometry.ProEtale.CondensedRing

-- Use the instances with which the arithmetic Fourier transform was defined.
attribute [-instance] CategoryTheory.sfbRegularAbMonoidal
attribute [-instance] WeilConjectures.CompletedCoefficientPushforward.hasDerived

namespace Langlands.Henniart.Laumon

/-- **Full faithfulness of Weil realization** (from BBD (5.1.2.5), p. 124). For every finite field
`k`, prime `ℓ ≠ char k` and separated `k`-scheme `X` of finite type, the Weil realization
`weilRealization k ℓ X : Dᵇc(X)⟦ℚ̄_ℓ⟧ ⥤ WeilComplex k ℓ X` is full and faithful. -/
def WeilRealizationFullyFaithfulStatement : Prop :=
  ∀ (k : Type u) [Field k] [Fintype k] (ℓ : ℕ) [Fact ℓ.Prime] [Fact (ringChar k ≠ ℓ)]
    (X : Over (Spec (.of k))) [LocallyOfFiniteType X.hom] [QuasiCompact X.hom]
    [IsSeparated X.hom],
    (weilRealization k ℓ X).Full ∧ (weilRealization k ℓ X).Faithful

/-- **Weil realization of Tate twists.** For every finite field `k`, prime `ℓ ≠ char k`,
separated `k`-scheme `X` of finite type and integer `d`, the arithmetic Tate twist
`K ↦ K ⊗ ℚ̄_ℓ,X(d)` (tensor product with `boundedConstructibleTateTwist ℓ X d 0`) followed by
Weil realization is naturally isomorphic to Weil realization followed by the Tate twist
`WeilComplex.tateTwist k ℓ X.left d` of Weil complexes. -/
def WeilRealizationTateTwistStatement : Prop :=
  ∀ (k : Type u) [Field k] [Fintype k] (ℓ : ℕ) [Fact ℓ.Prime] [Fact (ringChar k ≠ ℓ)]
    (X : Over (Spec (.of k))) [LocallyOfFiniteType X.hom] [QuasiCompact X.hom]
    [IsSeparated X.hom] (d : ℤ),
    letI : X.left.Over (Spec (.of k)) := ⟨X.hom⟩
    letI : LocallyOfFiniteType (X.left ↘ Spec (.of k)) :=
      inferInstanceAs (LocallyOfFiniteType X.hom)
    Nonempty (tensorRight (boundedConstructibleTateTwist ℓ X d 0) ⋙ weilRealization k ℓ X ≅
      weilRealization k ℓ X ⋙ WeilComplex.tateTwist k ℓ X.left d)

end Langlands.Henniart.Laumon
