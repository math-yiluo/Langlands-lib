import Langlands.Ngo.Counting.SchemeAverage

/-! # The neutral group over finite extensions -/

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Ngo.Counting

open Langlands.GroupScheme GaloisPoint

universe u

/-- Lang surjectivity and the neutral point order for every positive power
of geometric Frobenius, in a single geometric point group. -/
def DegreeNeutralStatement : Prop :=
  ∀ (k : Type u) [Field k] [Finite k] (G : CommGroupScheme (Spec (.of k)))
    [LocallyOfFiniteType G.X.hom] (n : ℕ), 0 < n →
    let σ := geometricFrobeniusOnPoints k G.toGrp
    let c := componentProjection k G
    let H := finiteTypeIdentityComponent G.toGrp
    (∀ x, c x = 1 → ∃ h, c h = 1 ∧ h * ((σ ^ n) h)⁻¹ = x) ∧
    Finite (FixedKernel c (σ ^ n)) ∧
    ∀ (E : Type u) [Field E] [Algebra k E] [Finite E], Module.finrank k E = n →
      ∀ j : E →ₐ[k] AlgebraicClosure k,
        ∃ e : affinePoints H (CommAlgCat.of k E) ≃ FixedKernel c (σ ^ n),
          ∀ y, (e y).val = neutralInclusion k G (Lie.affineMap H j y)

end Langlands.Ngo.Counting
