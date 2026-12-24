import Langlands.Stabilization.Geometric.Descent.InvariantSum
import Langlands.Stabilization.Geometric.Descent.EllipticQuotient
import Langlands.Stabilization.Geometric.Descent.WeightConjugation

/-! # Invariant descent from the rational expansion -/

open Langlands.Global Langlands.GroupScheme
open scoped CategoryTheory.MonObj Classical

set_option autoImplicit false

universe u v w r

namespace Langlands.Stabilization.Geometric.Descent

/-- The invariant formula (1.4) for an admissible elliptic label, given
compatible rational representatives and the original coefficient expansion. -/
def InvariantDescentStatement : Prop :=
  ∀ (F : Type u) [Field F] [NumberField F] (G Q : GlobalKGroup F)
    (q : GlobalCentralExtension G Q) (S : Finset (Place F)) (χ : q.globalKernel.Character)
    (T : GeometricTests χ S) (A : DistributionBasis χ S T) (C : CoefficientFamilies.{u,v,w,r} A)
    (e : A.Γ) (_ : e ∈ A.Γell) (_ : A.admissibleΓ e) (K : ∀ i, Levels (G.component i).G)
    (Z : InvariantSum.{u,v,w,r} A e K) (Y : InvariantExpansion A e K),
    Z.Compatible Y → RationalComponentRatioStatement.{u} →
    (∀ w : NumberField.InfinitePlace F, Sum.inl w ∈ S) →
    (∀ i, HyperspecialOutside S (K i)) → Y.Projects C →
    (Function.support fun c => Z.weight c * Z.inner c).Finite ∧ C.aEll e = Z.value

end Langlands.Stabilization.Geometric.Descent
