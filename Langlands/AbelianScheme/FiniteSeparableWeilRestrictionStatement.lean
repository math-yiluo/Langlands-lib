import Langlands.AbelianScheme.Basic
import Mathlib.FieldTheory.Separable

/-! # Weil restriction of an abelian scheme along a finite separable field extension -/

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

namespace Langlands.AbelianScheme

/-- The Weil restriction of an abelian scheme along a finite separable field extension is an
abelian scheme (Bosch, Lütkebohmert and Raynaud, *Néron models*, §7.6, Lemma 1, Theorem 4 and
Proposition 5). Let `L → L'` be a finite separable field extension, write
`g = Spec.algebraMap L L'`, and let `B'` be an abelian scheme over `Spec L'`. Then there are an
abelian scheme `R` over `Spec L` and a homomorphism `ε : R ×_L L' ⟶ B'` of abelian schemes over
`Spec L'` such that, for every scheme `T` over `Spec L`, sending an `L`-morphism `p : T ⟶ R` to
its base change `p ×_L L' : T ×_L L' ⟶ R ×_L L'` followed by `ε` is a bijection from the
`L`-morphisms `T ⟶ R` onto the `L'`-morphisms `T ×_L L' ⟶ B'`. -/
def FiniteSeparableWeilRestrictionStatement : Prop :=
  ∀ (L L' : Type u) [Field L] [Field L'] [Algebra L L'],
    Module.Finite L L' → Algebra.IsSeparable L L' →
    ∀ B' : AbelianScheme (Spec (.of L')),
      ∃ (R : AbelianScheme (Spec (.of L)))
        (ε : (baseChange (Spec.algebraMap L L')).obj R ⟶ B'),
        ∀ T : Over (Spec (.of L)),
          Function.Bijective (fun p : T ⟶ R.X =>
            (Over.pullback (Spec.algebraMap L L')).map p ≫ (groupHom ε).hom.hom)

end Langlands.AbelianScheme
