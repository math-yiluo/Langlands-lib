import Langlands.Correspondence.Laumon.EulerPoincare

noncomputable section

universe u

open CategoryTheory Limits AlgebraicGeometry
open AlgebraicGeometry.ProEtale AlgebraicGeometry.ProEtale.CondensedRing
open scoped AlgebraicGeometry.ProEtale

attribute [-instance] CategoryTheory.sfbRegularAbMonoidal
attribute [-instance] WeilConjectures.CompletedCoefficientPushforward.hasDerived

namespace Langlands.Henniart.Laumon

attribute [local instance] Langlands.LocalField.Laurent.valuativeRel

/-- **Stalks of a lisse cohomology sheaf** (Laumon (2.2.1), p. 155; Raynaud 1965, §2, p. 131).
Let `K` be a bounded constructible complex on a smooth curve `X` over a finite field `k`. If the
cohomology sheaf `𝓗^i K` is lisse on an open `U`, then at every closed point `z ∈ U` the
geometric stalk of `𝓗^i` of the Weil realization of `K` on `X_k̄` has the dimension of the
generic geometric stalk of `𝓗^i K`. -/
def LisseStalkDimensionStatement : Prop :=
  ∀ (k : Type u) [Field k] [Fintype k] (ℓ : ℕ) [Fact ℓ.Prime] [Fact (ringChar k ≠ ℓ)]
    (X : Over (Spec (.of k))) [SmoothOfRelativeDimension 1 X.hom] [LocallyOfFiniteType X.hom]
    [IsSeparated X.hom] [QuasiCompact X.hom] [IsIntegral X.left]
    (K : Dᵇc(X.left)⟦Profinite.padicAlgClRingObj ℓ⟧) (i : ℤ) (U : X.left.Opens),
    ProEtale.IsAdicLisseSheaf ((U.ι)^*ᵃ[ℓ].obj (curveCohomologySheaf ℓ X.left K i)) →
    ∀ z : X.left.finitePoints, z.1 ∈ U →
      stalkDimension k ℓ X K i z =
        Module.finrank (PadicAlgCl ℓ) (genericStalk ℓ X.left (curveCohomologySheaf ℓ X.left K i))

set_option synthInstance.maxHeartbeats 400000 in
/-- **Existence of a completion choice at a closed point** (Laumon (2.2.1), p. 155). At every
closed point `z` of a smooth curve `X` over a finite field there is a `PointCompletionChoice`:
an affine open `W ∋ z`, a place `Q` of `K(X)^sep` above `z` and a completion datum at `Q`. -/
def PointCompletionChoiceExistenceStatement : Prop :=
  ∀ (k : Type u) [Field k] [Fintype k] (ℓ : ℕ) [Fact ℓ.Prime] [Fact (ringChar k ≠ ℓ)]
    (X : Over (Spec (.of k))) [SmoothOfRelativeDimension 1 X.hom] [LocallyOfFiniteType X.hom]
    [IsSeparated X.hom] [QuasiCompact X.hom] [IsIntegral X.left] (z : X.left),
    z ∈ X.left.finitePoints → Nonempty (PointCompletionChoice X.left z)

set_option synthInstance.maxHeartbeats 400000 in
/-- **The Swan conductor does not depend on the completion choice** (Laumon (2.2.1), p. 155;
(2.1.2.5)). For a lisse sheaf `F` on a nonempty open `U` of a smooth curve `X` over a finite
field and a closed point `z` of `X`, any two `PointCompletionChoice`s at `z` give the same
`completionSwan` of `F`. -/
def CompletionSwanIndependenceStatement : Prop :=
  ∀ (k : Type u) [Field k] [Fintype k] (ℓ : ℕ) [Fact ℓ.Prime] [Fact (ringChar k ≠ ℓ)]
    (X : Over (Spec (.of k))) [SmoothOfRelativeDimension 1 X.hom] [LocallyOfFiniteType X.hom]
    [IsSeparated X.hom] [QuasiCompact X.hom] [IsIntegral X.left]
    (U : X.left.Opens) [Nonempty U] (F : ProEtale.LisseSheaf ℓ U) (z : X.left),
    z ∈ X.left.finitePoints → ∀ c c' : PointCompletionChoice X.left z,
      completionSwan U ℓ F c.datum = completionSwan U ℓ F c'.datum

set_option synthInstance.maxHeartbeats 400000 in
/-- **The Swan conductor vanishes where the sheaf is lisse** (Laumon (2.2.1), p. 155). For a
lisse sheaf `F` on a nonempty open `U` of a smooth curve `X` over a finite field and a closed
point `z ∈ U`, every `PointCompletionChoice` at `z` gives `completionSwan` zero: the local
monodromy of `F` at a place above `z` is unramified. -/
def UnramifiedCompletionSwanStatement : Prop :=
  ∀ (k : Type u) [Field k] [Fintype k] (ℓ : ℕ) [Fact ℓ.Prime] [Fact (ringChar k ≠ ℓ)]
    (X : Over (Spec (.of k))) [SmoothOfRelativeDimension 1 X.hom] [LocallyOfFiniteType X.hom]
    [IsSeparated X.hom] [QuasiCompact X.hom] [IsIntegral X.left]
    (U : X.left.Opens) [Nonempty U] (F : ProEtale.LisseSheaf ℓ U) (z : X.left),
    z ∈ X.left.finitePoints → z ∈ U → ∀ c : PointCompletionChoice X.left z,
      completionSwan U ℓ F c.datum = 0

/-- **The local inputs of `LocalTermsStatement`**: `LisseStalkDimensionStatement`,
`PointCompletionChoiceExistenceStatement`, `CompletionSwanIndependenceStatement` and
`UnramifiedCompletionSwanStatement` together. -/
def LocalTermsInputStatement : Prop :=
  LisseStalkDimensionStatement.{u} ∧ PointCompletionChoiceExistenceStatement.{u} ∧
    CompletionSwanIndependenceStatement.{u} ∧ UnramifiedCompletionSwanStatement.{u}

end Langlands.Henniart.Laumon
