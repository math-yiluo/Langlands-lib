import Langlands.Stabilization.Geometric.RationalRadicalConjugation
import Langlands.Stabilization.Geometric.LeviParabolicSubgroups

/-! # Radical translates of strongly regular parabolic elements -/

noncomputable section
open CategoryTheory AlgebraicGeometry Langlands.GroupScheme Langlands.Global
open scoped CategoryTheory.MonObj
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

universe u

namespace Langlands.Stabilization.Geometric

/-- Conjugation by the radical parametrizes a whole right translate at a
strongly regular point. This holds over one field and in the product
height subgroup, with the conjugators themselves in its radical. -/
def StronglyRegularRadicalStatement : Prop :=
  RationalRadicalConjugationStatement.{u} →
  (∀ {k : Type u} [Field k] [CharZero k] (C : Component k)
    {P U : GroupScheme (Spec (CommRingCat.of k))} (p : P ⟶ C.G) (j : U ⟶ P),
    IsClosedSubgroup p → IsClosedSubgroup j → IsUnipotent U →
    (SubgroupFunctor.range j).IsNormal → ∀ t : rationalPoints P,
    let x := rationalPoints.map p t
    let r := rationalPoints.map (j ≫ p)
    C.StronglyRegular x → ∀ u : rationalPoints U, ∃! v : rationalPoints U,
      r v * x * (r v)⁻¹ = x * r u) ∧
  (UnipotentRadicalCellsStatement.{u} →
    ∀ {F : Type u} [Field F] [NumberField F] {M G : GlobalKGroup F}
      {m : GlobalLeviEmbedding M G} {i : M.Index} (R : m.RationalParabolic i)
      (Z : GlobalCentralTorus G) (V : Finset (Place F)),
      (∀ w : NumberField.InfinitePlace F, Sum.inl w ∈ V) →
      ∀ x : Z.domain V (G.indices V (m.index i)), x ∈ R.parabolicGroup Z V →
      (∀ w : V, ((G.localGroup w.val).component (G.indices V (m.index i) w)).StronglyRegular
        (x.val w)) → ∀ u : R.radicalGroup Z V,
      IsConj x (x * u.val) ∧ ∃! v : R.radicalGroup Z V,
        v.val * x * v.val⁻¹ = x * u.val)

end Langlands.Stabilization.Geometric
