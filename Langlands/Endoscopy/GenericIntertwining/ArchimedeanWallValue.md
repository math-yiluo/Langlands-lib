# Specialization of opposite meromorphic operators at a wall

This module isolates the passage from two identities for **unnormalized**
operators to regular, inverse values after scalar normalization. The model
for this argument is the same-Levi normalization of AGIKMS, arXiv:2410.13504v3,
§1.7 p. 25 and Appendix A.6 p. 151. All assertions here are internal analytic
lemmas. The hypotheses on products, pairings and scalar factors must be
verified separately for the integrals and their measures.

Let $E,F$ be complete complex polynormable spaces with uniformly compatible
addition. Let $j:E\to H$ and $k:F\to K$ be continuous linear injections into
Hilbert spaces. For $A(z):E\to F$, `Regular k A a S` means that replacing
$A(a)$ by $S$ makes each orbit $A(z)x$ analytic at $a$ after applying $k$
and after applying each continuous linear functional on $F$. Such a value is
unique by continuity after $k$ and injectivity. The dependence of the
neighborhood of analyticity on the vector or test is allowed.

## Hypotheses and conclusion of `specialize`

Suppose $A(z)$ and $B(z)$ act in opposite directions and each fixed-vector
orbit satisfies `HasPoleBound` at $a$. Let $c,d$ be meromorphic at $a$.
On a punctured neighborhood assume `ProductScalar`, meaning
$BA=m\,1_E$ and $AB=m\,1_F$, and assume $cdm=1$. On a nontrivial filter
approaching $a$ within this punctured neighborhood assume eventually
$d=\overline c$ and `Paired`, meaning
$$
  \langle kAx,ky\rangle = \langle jx,jBy\rangle
$$
for all $x,y$. Then $cA,dB$ are inverse on a punctured neighborhood and have
regular values at $a$ given by a linear equivalence and its inverse. Both
values preserve the auxiliary norms.

## Argument

Rescaling the product gives inverses. Rescaling the pairing gives
adjointness on the approach filter. Together these give isometries there.
The pole removal lemma in `ArchimedeanWallRegularity` now applies to each
normalized orbit. Uniqueness of limits in the Hilbert spaces and injectivity
make the resulting maps linear. Taking limits preserves the two norm identities.

To pass the inverse identity through the limit, `Regular.vary` allows the
argument of the outer operator to vary. When $ju(z)\to jv$, the difference
of the two images under $k(cA)$ has norm $\|ju(z)-jv\|$ on the approach
filter. Thus it suffices to know convergence for the fixed argument $v$.
Applying this in both orders proves the identities at $a$.

Finally `continuous_of_isometry` gives continuity for the original Fréchet
topologies under the explicit real locally convex, countability, completeness,
Hausdorff and Baire hypotheses of `frechetClosedGraphLift`. The norm identity
first gives continuity into the auxiliary Hilbert space. The closed graph
lift then agrees with the given linear map by injectivity.
