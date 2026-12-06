# Constant terms as matching tests at split places

Let `F` be a nonarchimedean local field and `E` a commutative `F`-algebra with an
`F`-algebra isomorphism `e : E ≃ F^d` that is a homeomorphism. Let `B` be the standard
block shape of `GL_{md}(F)` with `d` blocks of size `m > 0` (`cyclicInductionSplitBlockShape`).
`cyclicInductionSplitLeviContinuousEquiv` identifies `GL_m(E)` with its Levi
`GL_m(F)^d` through the split coordinates.

`CyclicInductionSplitConstantTermMatchingStatement` assumes the following:

- `σ` is a generator of order `d` (`IsCyclicAlgebra σ d`) that acts on the split
  coordinates by the cyclic shift `splitCyclicShift`;
- `e₀` is a unit of `E` with `σ e₀ = (-1)^(m(d-1)) e₀`;
- the Haar measure `μG` on `GL_{md}(F)` gives the standard maximal compact subgroup
  mass one;
- the Haar measure `μH` on `GL_m(E)` is carried by the split coordinates to the
  normalized Levi Haar measure `orbitalDescentLeviHaar F B`.

Let `φ` be a Schwartz–Bruhat function on `GL_{md}(F)`. Its normalized constant term
(`normalizedParabolicConstantTerm`) is the function
`δ_P(L)^{1/2} ∫_U ∫_K φ(k⁻¹ L u k) dk du` on the Levi. The pullback of this constant term
along the split coordinates matches `φ` (`AreWeightedTransferMatching`). The embedding is
the restriction of scalars for the basis `b` (`algebraRestrictionEmbedding b m`). The weight
character is trivial, and the transfer factor is `algebraInductionTransferFactor`, built
from the residue-normalized absolute value of `F`.
`cyclicInductionSplitConstantTermMatching` proves this.

The proof composes two results. `nonarchimedeanParabolicOrbitalDescent` gives ordinary
parabolic orbital descent for the normalized constant term, with the normalized Levi
Haar measure. `cyclicInductionSplitOrbitalDescent` turns ordinary descent into cyclic
induction matching at a split place. The hypothesis on `μH` identifies the quotient
measures used by the two statements. The residue-normalized absolute value is
nonnegative, as the split statement requires. This is the constant-term choice of matching
tests at the split places in Henniart–Herb, *Automorphic Induction for GL(n)*, §7.8.
