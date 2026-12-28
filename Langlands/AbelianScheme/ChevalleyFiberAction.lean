import Langlands.AbelianScheme.AffineDimensionAt
import Langlands.AbelianScheme.QuasiLiftStabilizers

/-! # Restricting a geometric fibre action to an abelian variety -/

universe u

open CategoryTheory AlgebraicGeometry

namespace Langlands.AbelianScheme

/-- The neutral Chevalley quotient on the selected fibre admits a quasi-lift.
The resulting finite homomorphism into the full fibre restricts each action
with affine geometric stabilizers to one with finite geometric stabilizers. -/
def ChevalleyFiberActionStatement : Prop :=
  ∀ (F K : Type u) [Field F] [Field K] [Finite F] [Algebra F K] [Algebra.IsAlgebraic F K]
    [IsAlgClosed K] (S : Scheme.{u}) (P : CommGroupScheme S) (d : ℕ)
    [SmoothOfRelativeDimension d P.X.hom] (x : Spec (.of K) ⟶ S) (t : Spec (.of K)) (δ : ℕ),
    HasAffineDimensionAt P (x t) δ →
    let G := (CommGroupScheme.baseChange x).obj P
    ∃ (H : CommGroupScheme (Spec (.of K))) (i : H ⟶ G)
      (A : AbelianScheme (Spec (.of K))) (q : H ⟶ A.toCommGroupScheme)
      (N : ℕ) (a : A.toCommGroupScheme ⟶ H),
      GroupScheme.IsRelativeIdentityComponent G.toGrp (CommGroupScheme.groupHom i) ∧
      IsGeometricChevalleyQuotient H A q ∧
      SmoothOfRelativeDimension δ (CommGroupScheme.kernel q).X.hom ∧
      A.HasRelativeDimension (d - δ) ∧ 0 < N ∧ a ≫ q = N • 𝟙 A.toCommGroupScheme ∧
      IsFinite (CommGroupScheme.hom (a ≫ i)) ∧
      ∀ (X : Over S) (b : GroupScheme.SchemeAction P.toGrp X), b.HasAffineStabilizers →
        ((GroupScheme.Lie.pullAction x b).restrict
          (CommGroupScheme.groupHom (a ≫ i))).HasFiniteStabilizers

end Langlands.AbelianScheme
