import Langlands.Stabilization.Local.Weighted.Expansions.NormNaturality

/-! # Affine representability of the norm pullback -/

noncomputable section

namespace Langlands.Stabilization.Local.Weighted.Expansions

open CategoryTheory NormRows
open scoped TensorProduct

universe u

/-- Given an affine base, one coordinate algebra represents the iterated
pullback. The equivalences are required to be natural on all coordinates. -/
def AffineNormStatement : Prop :=
  ∀ {K : Type u} [Field K] {I : Type} [Fintype I] {N : ℕ} [NeZero N]
    {J : Type u} [Fintype J]
    (E : J → (I → ZMod N) → IntermediateField K (AlgebraicClosure K))
    [∀ j m, FiniteDimensional K (E j m)]
    (T : CommAlgCat.{u} K ⥤ CommGrpCat.{u}) (B : CommAlgCat.{u} K)
    (_ : (T ⋙ forget CommGrpCat).CorepresentableBy B)
    (i : ∀ R, T.obj R →* (I → Rˣ)),
    (∀ {R S} (f : R ⟶ S) (t : T.obj R) l, i S (T.map f t) l = Units.map f.hom.toMonoidHom (i R t l)) →
    ∃ (D : CommAlgCat.{u} K)
      (e : ∀ R : CommAlgCat.{u} K, (D ⟶ R) ≃ Points E (i R) (monomials I N R)),
      ∀ {R S : CommAlgCat.{u} K} (f : R ⟶ S) (g : D ⟶ R),
        (e S (g ≫ f)).val.1 = T.map f (e R g).val.1 ∧
        (∀ j l, ((e S (g ≫ f)).val.2 j).val.1 l =
          Units.map f.hom.toMonoidHom (((e R g).val.2 j).val.1 l)) ∧
        (∀ j m, ((e S (g ≫ f)).val.2 j).val.2 m =
          Units.map (Algebra.TensorProduct.lTensor (S := E j m) (E j m) f.hom).toMonoidHom
            (((e R g).val.2 j).val.2 m))

end Langlands.Stabilization.Local.Weighted.Expansions

#check Langlands.Stabilization.Local.Weighted.Expansions.AffineNormStatement
