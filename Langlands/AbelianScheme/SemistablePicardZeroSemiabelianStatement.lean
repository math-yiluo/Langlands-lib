import Langlands.AbelianScheme.PicardIdentityComponent
import Langlands.AbelianScheme.PotentialSemistableReductionStatement
import Langlands.AbelianScheme.SemistableCurve

/-! # `Pic⁰` of a semistable curve over an algebraically closed field is semiabelian -/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry

namespace Langlands.AbelianScheme

/-- The identity component of the Picard scheme of a proper semistable curve over an
algebraically closed field is an extension of an abelian variety by a split torus (Bosch,
Lütkebohmert and Raynaud, *Néron models*, §9.2, Example 8: the normalization sequence
`1 → T → Pic⁰_{X/k} → ∏ᵢ Pic⁰_{X̃ᵢ/k} → 0`, with `T` a torus and `X̃ᵢ` the normalizations of
the irreducible components). For an algebraically closed field `k`, a proper morphism
`p : X ⟶ Spec k` with `IsSemistableCurveOverField p`, and a commutative group scheme `P`
over `k` with `IsPicardIdentityComponent p P`, the identity component of `P`, given by a
homomorphism `i : H ⟶ P` with `IsRelativeIdentityComponent`, has a
`SplitSemiabelianPresentation`. -/
def SemistablePicardZeroSemiabelianStatement : Prop :=
  ∀ (k : Type u) [Field k] [IsAlgClosed k] (X : Scheme.{u}) (p : X ⟶ Spec (.of k))
    (P : CommGroupScheme (Spec (.of k))),
    IsProper p → IsSemistableCurveOverField p → IsPicardIdentityComponent p P →
      ∃ (H : CommGroupScheme (Spec (.of k))) (i : H ⟶ P),
        Langlands.GroupScheme.IsRelativeIdentityComponent P.toGrp
            (CommGroupScheme.groupHom i) ∧
          Nonempty (SplitSemiabelianPresentation H)

end Langlands.AbelianScheme
