# Evaluating a discrete series character on an inverse coefficient

Let $G={}^0G$ be of inner type and let $\pi$ be an irreducible discrete series
for a Haar measure $\mu$. For a nonzero $K$-finite vector $x$ put
$f(g)=\langle x,\pi(g^{-1})x\rangle$. If $\Theta$ is a regular character
function of $\pi$ with trivial split character and $f\Theta$ is integrable,
`discreteSeries_character_self_integral` gives

$$
 \int f(g)\Theta(g)\,d\mu(g) = D_x\|x\|^2,
$$

where $D_x$ is `diagonalSchurFactor R μ π x` of `DiscreteSeriesSelfPairing`.
`discreteSeries_character_integral_ne_zero_of_isEquivalent` transports the
trace along a bounded intertwining isomorphism. The same integral is nonzero
if $\Theta$ represents any equivalent representation, still assuming
integrability.

This evaluation applies Schur orthogonality to the trace as in N. R. Wallach,
*Real Reductive Groups I* (1988), §1.3.3 and §8.7.3, printed pp. 23–24 and
325. Here is how the finite sum used in Lean is obtained.

1. `OrderZero.common_trace_with_vector` adapts the compression in
   `CommonCompactTrace`. Given the finite-dimensional source of a family of
   equivariant tests, admissibility places the images of all intertwiners in a
   common finite-dimensional $K$-stable space. Adjoin the line through $x$.
   All vectors in the enlarged space are $K$-finite and this space still
   contains the ranges of the integrated operators, by equivariance. Its
   orthonormal basis $v_i$ therefore computes each trace, and Parseval gives
   $\sum_i |\langle v_i,x\rangle|^2=\|x\|^2$.
2. Apply this to the left translate space of $f$. As in
   `TemperedCharacterTraceOrderZeroReductionProof`, the difference of the
   character and the finite sum of diagonal coefficients is locally integrable
   and pairs to zero with every equivariant smooth compactly supported test
   from this space. Equivariant smoothing and cutoff extend the vanishing to
   $f$. The products with the diagonal coefficients are integrable by the two
   square-integrability bounds. The character product is integrable by
   hypothesis.
3. Evaluate the resulting finite sum by `discreteSeries_diagonal_pairing`
   and the squared coordinate identity from the first step.
