import Langlands.AlgebraicGeometry.Picard.AmpleDivisorGeometricallyConnectedStatement
import Langlands.AlgebraicGeometry.Picard.AmpleDivisorZeroLocusConnected
import Langlands.AlgebraicGeometry.Picard.AmpleInverseFirstCohomologyVanishingProof

/-! # Geometric connectedness of the support of an effective ample divisor

Proof of `AmpleDivisorGeometricallyConnectedStatement` (Stacks Project, Lemma 33.48.3, tag 0FD9;
Milne, *Jacobian varieties*, Lemma 10.3): the reduction
`AmpleDivisorZeroLocus.ampleDivisorGeometricallyConnected_of_vanishing` applied to the vanishing
of `H¹(X, L⁻ᵐ)` for `m ≫ 0`, `ampleInverseFirstCohomologyVanishing` (Stacks Project,
Lemma 33.48.2, tag 0FD8). -/

universe u

namespace Langlands.AlgebraicGeometry.Picard

/-- **Geometric connectedness of the support of an effective ample divisor** (Stacks Project,
Lemma 33.48.3; Milne, *Jacobian varieties*, Lemma 10.3): for `q : W ⟶ Spec k` smooth of relative
dimension `d + 2`, proper and geometrically connected, an ample line bundle `M` on `W`, a global
section `t` of `M ^ n` with `n ≥ 1`, and a closed immersion `j : Y ⟶ W` whose image is the
vanishing locus of `t`, the composite `j ≫ q` is geometrically connected. -/
theorem ampleDivisorGeometricallyConnected : AmpleDivisorGeometricallyConnectedStatement.{u} :=
  AmpleDivisorZeroLocus.ampleDivisorGeometricallyConnected_of_vanishing
    ampleInverseFirstCohomologyVanishing

end Langlands.AlgebraicGeometry.Picard
