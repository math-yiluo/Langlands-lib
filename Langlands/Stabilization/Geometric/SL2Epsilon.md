# The diagonal epsilon test in the split $SL_2$ trace formula

This module combines the rank-one geometry, the torus trace calculation
and the linear construction of the epsilon test for Arthur, *A stable
trace formula III*, Corollary 3.3(a), p. 41. Use the single-component
data `SL2ParabolicData`, identifying the ambient group with split $SL_2$,
the unique proper standard Levi with its diagonal torus $M$, and the
central torus with the trivial group. The Weyl orders in these data are
the orders of the corresponding normalizer quotients.

## Inputs

Use a product evaluation on the source and the two-place intersection
for local cuspidality spaces $C$ and local zero spaces $J$. The ordinary
and distinguished maps in the epsilon data have local lifts on the
ordinary orbital classes of $M$, with cuspidality preserved. Use a
regular orbital normalization on $M$ and a trace expansion with its
orbital support conditions. Assume the invariant block generation
condition on $M$ and the invariant trace expansion there. These are the
geometric inputs from *A stable trace formula I*, §§2 and 10.

Assume `Binary` on admissible products for the ordinary elliptic
indices. This supplies the two splitting tables, the common ordinary
values, the archimedean comparison and the finite-place identities for
the distinguished maps. The only additional finiteness input is finite
support of the invariant parabolic summand at the given test.

## Proof

`diagonalEpsilon` constructs a linear map to the tests on the torus.
`diagonalEpsilon_cuspidal` places the result in the cuspidal product
span. For an index with nonzero invariant coefficient,
`elliptic_of_torus` applies the orbital support theorem. The proper
endoscopic sum is zero and there is no proper inducing Levi, leaving
only the ordinary elliptic generators. Thus both the local splitting
formula and the ordinary-coordinate formula for the constructed test
apply at every contributing index.

`diagonal_summands` extends each weighted difference from products by
linearity and multiplies by the common coefficient. This gives the
orbital summand of the constructed test on $M$. That family has finite
support by the geometric expansion. Adding back the finitely supported
invariant summand proves `finite_endoscopicTerm`. The subtraction can
therefore be made inside the sum. The unique Levi contributes the
computed Weyl ratio, and the torus trace has no proper terms.

For $g=\epsilon_M(f)$, `diagonal_application` concludes
$$
 V_{\rm fin}(G,M)=\{v\in V : v\text{ is finite}\},\qquad
 \frac{|W_0^M|}{|W_0^G|}=\frac12,\qquad
 I_{\rm par}^{\mathcal E}(f)-I_{\rm par}(f)
     =\tfrac12\widehat I^M(g_M).
$$
The last argument is the full invariant evaluation of $g$. Its
ordinary entries are prescribed by the epsilon formula. Entries at
nonorbital indices are obtained by evaluating the actual test.
