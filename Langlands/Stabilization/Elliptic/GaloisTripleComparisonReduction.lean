import Langlands.Stabilization.Elliptic.GaloisTriple
import Langlands.Stabilization.Elliptic.DualIsomorphismRealization

/-! # Comparison of existing triples via realization for matrix L-groups -/

namespace Langlands.Stabilization.Elliptic

open Endoscopy.Generic Endoscopy.Parameter

set_option autoImplicit false

/-- The comparison clauses for two existing Galois triples follow from
realization of isomorphisms of the matrix L-groups of quasi-split groups. -/
def GaloisTripleComparisonReductionStatement : Prop :=
  DualIsomorphismRealizationStatement →
    ∀ {F : Type} [Field F] [NumberField F] {L : MatrixLGroup Gal(AlgebraicClosure F/F)}
      (A B : GaloisEllipticTriple F L),
      (∀ x, A.toGaloisEllipticDatum.IsIso B.toGaloisEllipticDatum x → ∃ e, A.Realizes B e x) ∧
      ∀ e e' x x', A.Realizes B e x → A.Realizes B e' x' →
        (A.InnerRelated B e e' ↔ x' * x⁻¹ ∈ B.D.outKernel)

end Langlands.Stabilization.Elliptic
