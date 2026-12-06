# Two-block gamma composition and the adjacent inverse

`OppositeCompositionIsScalar` states that the composite of two opposite
unnormalized operators becomes the identity after multiplication by a scalar.
It uses `inducedIdentity` with the target indexed by the square of the swap.
`GammaCompositionFor` uses the product of the two Rankin–Selberg gamma values
as this scalar. For adjacent slots \(i,j\), it evaluates the gamma factors of
\(\pi_i\times\widetilde\pi_j\) and \(\pi_j\times\widetilde\pi_i\) at
\(s_i-s_j\) and \(s_j-s_i\), respectively. The presentations use the signed
lifts and the field Haar measure self-dual for \(\psi\). The formula is
required on a nonempty open set at points where the presentations are regular.

`TwoBlockGammaCompositionStatement` restricts the formula to a standard
two-block shape. The scalar product is motivated by Shahidi's Plancherel
measure calculation in *Fourier transforms of intertwining operators and
Plancherel measures for GL(n)* (1984), §6. The Lean statement uses
`IsSelfDualUnnormalizedPresentation` to fix the lift and measure conventions.
It quantifies over irreducible admissible blocks and uses Langlands pair factors.

`NormalizedAdjacentInverseReductionStatement` is the implication from this
two-block formula to `NormalizedAdjacentInverseStatement`. It corresponds to
regrouping the adjacent slots in induction in stages and expressing the
gamma values through the normalizing factors in the adjacent inverse relation.
