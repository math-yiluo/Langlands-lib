import Langlands.Stabilization.Local.Weighted.Expansions.NormCoordinates

/-! # Coefficient maps for the norm coordinates -/

noncomputable section

namespace Langlands.Stabilization.Local.Weighted.Expansions

open scoped TensorProduct
open NormRows

universe u

/-- Coefficient change on the tensor equations, compatible over the
algebraic closure with the explicit coordinates on the free factors. -/
def NormNaturalityStatement : Prop :=
  ∀ {K : Type u} [Field K] [CharZero K] {I : Type} [Fintype I] {N : ℕ}
    {J : Type u} [Fintype J]
    (E : J → (I → ZMod N) → IntermediateField K (AlgebraicClosure K))
    [∀ j m, FiniteDimensional K (E j m)] {R R' : Type u} [CommRing R] [CommRing R']
    [Algebra K R] [Algebra K R'] (f : R →ₐ[K] R')
    {T T' : Type u} [CommGroup T] [CommGroup T'] (b : T →* T')
    (i : T →* (I → Rˣ)) (i' : T' →* (I → R'ˣ)),
    (∀ t l, i' (b t) l = Units.map f.toMonoidHom (i t l)) →
    ∃! g : Points E i (monomials I N R) →* Points E i' (monomials I N R'),
      (∀ w, (g w).val.1 = b w.val.1) ∧
      (∀ w j l, ((g w).val.2 j).val.1 l = Units.map f.toMonoidHom ((w.val.2 j).val.1 l)) ∧
      (∀ w j m, ((g w).val.2 j).val.2 m =
        Units.map (Algebra.TensorProduct.lTensor (S := E j m) (E j m) f).toMonoidHom
          ((w.val.2 j).val.2 m)) ∧
      ∀ [Algebra (AlgebraicClosure K) R] [Algebra (AlgebraicClosure K) R']
        [IsScalarTower K (AlgebraicClosure K) R] [IsScalarTower K (AlgebraicClosure K) R'],
        (∀ c, f (algebraMap (AlgebraicClosure K) R c) = algebraMap (AlgebraicClosure K) R' c) →
        ∀ j₀ w, chart E j₀ i' (g w) = (b (chart E j₀ i w).1,
          fun a => Units.map f.toMonoidHom ((chart E j₀ i w).2 a))

end Langlands.Stabilization.Local.Weighted.Expansions

#check Langlands.Stabilization.Local.Weighted.Expansions.NormNaturalityStatement
