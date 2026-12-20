# Matching both regular parameters across local fields

Let $A,B$ be based data with common finite action and a nonstandard
isogeny $\psi$, and fix a corresponding Levi pair. Put
$N=\max(\operatorname{rk} X_A,\operatorname{rk} X_B)$.
`pairedPrimeBound` takes the larger of `eventualBound N` from
`GoodPrimeProof` and `parameterModulus ψ` from `ParameterPrime`. The
first ensures Waldspurger's rank tests above that bound. The second
excludes the divisors of twice the product of the two cleared lattice
indices and both Weyl group orders. This sufficient bound is independent
of the fields, the finite common action and the Lie parameters.

`PairedMatchingStatement` uses two nonarchimedean local fields $F,L$ and
a finite field $k$, with both residue cardinalities equal to $|k|$ and
$\operatorname{char} k$ strictly above this bound. Starting with an
unramified quotient of the absolute Galois group of $F$, there is a
surjective continuous quotient of the absolute Galois group of $k$ and
an unramified quotient over $L$ with compatible tame label coordinates
over both fields. Here continuity of the finite quotient is expressed by
openness of its kernel.

For **every** such choice of compatible coordinates `P,Q`, the two
residue prime conditions and the two geometric unit tests hold. The maps
$j,j'$ induced by the toral map on regular stable parameters exist
uniquely. `PairedMatching` asserts that each preserves integrality and
that

$$
   b \sim_{P,Q} c \quad\Longleftrightarrow\quad j(b) \sim_{P,Q} j'(c).
$$

Here $\sim_{P,Q}$ means that the two geometric orbits come from tame
representatives with a common stable admissible label, as in
`RegularParameter.Matches`. Matched images agree in integrality. Every
parameter of the first datum over either field has a simultaneous match
over the other field. The bijectivity of $j,j'$ gives coverage on the
second datum as well.

This is the parameter part of simultaneous transfer. It combines
`PairedLabellingExistenceStatement` and `PairedLabellingStatement` with
the single-datum tame and regular labelling results, passing from the
graph of a labelling function to the intrinsic matching relation. No
comparison of orbital integrals is asserted here.
