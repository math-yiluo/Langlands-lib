import Langlands.Representation.CuspidalSupport.RationalSummandTensorQuasiInverseReduction
import Langlands.Representation.CuspidalSupport.RationalSummandHomEquivalenceProof

/-! # Renard VI.4.1, Theorem, the quasi-inverse (VI.4.1.4)

The compact induction `Π` from the common norm kernel of an irreducible
subrepresentation of the restriction of an irreducible cuspidal representation
lies in the actual inertia block, and for every object `τ` of the block the
evaluation `Hom_G(Π, τ) ⊗[ℤ] V_Π → τ`, `α ⊗ w ↦ α(w)`, is surjective with kernel
the span of the balancing differences `(r ≫ α) ⊗ w − α ⊗ r(w)`, `r ∈ End Π`;
that is, the evaluation `Hom_G(Π, τ) ⊗_R V_Π → τ` is bijective. The published
reduction `rationalSummandTensorQuasiInverse_of_homEquivalence` is applied to the
published proof `rationalSummandHomEquivalence` of the VI.4.1 Theorem. -/

namespace Langlands.CuspidalSupport

universe uF uV

/-- Renard VI.4.1, Theorem, the quasi-inverse (VI.4.1.4): for an irreducible
cuspidal `π` and an irreducible smooth `ρ` of the common norm kernel with an
injective equivariant map into the restriction of `π`, the compact induction `Π`
of `ρ` lies in the actual inertia block, and for every object `τ` of the block
the evaluation `(Π ⟶ τ) ⊗[ℤ] V_Π → τ`, `α ⊗ w ↦ α(w)`, is surjective with kernel
the span of the balancing elements `(r ≫ α) ⊗ w - α ⊗ r(w)`, `r : End Π`. -/
theorem rationalSummandTensorQuasiInverse :
    RationalSummandTensorQuasiInverseStatement.{uF, uV} :=
  rationalSummandTensorQuasiInverse_of_homEquivalence
    rationalSummandHomEquivalence.{uF, uV}

end Langlands.CuspidalSupport
