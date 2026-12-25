# Compact ranks and the regular germ

The proof of `packetMultiplicity` begins with a compact approximation
\(C_n\). By `compactApproximation` the integrated action \(T_n\) of its
test has range in the compact type space and fixes that space. Restriction
to its own finite dimensional range therefore gives the identity.
`FiniteRankEnd.trace_eq_subspace` identifies its trace with the natural
number \(d_n=\dim\operatorname{im}T_n\). If the character values on the
tests eventually equal \(c\), these ranks eventually equal a fixed
\(d\) with \(c=d\).

Suppose \(d\leq 1\) and choose \(w\) with \(\Omega(w)\ne 0\) for a
nonzero Whittaker functional. For any \(v\) take a sufficiently late index
where the rank is \(d\) and all Whittaker functionals recover their
values on both vectors after applying \(T_n\). Then \(T_nw\ne0\), so
\(T_nv\) is a scalar multiple of \(T_nw\). Evaluating with \(\Omega\)
and any other functional \(\ell\) gives
\(\ell(v)=\ell(w)\Omega(v)/\Omega(w)\).

`quotientOrbits` excludes every other regular support and every lower
support at the chosen representative. As in `ordinaryCoefficient`,
`orbitCell` gives eventual vanishing of their terms and value one on
the selected term. The finite expansion permits simultaneous bounds.
`latticeTest` transports this calculation to the compact character tests
by conjugation invariance. Thus their eventual character value is the
selected coefficient and the compact rank argument applies.

The norm of a sum of natural numbers in the complex field is their real
sum. If it equals one, every rank is at most one and the proportionality
argument supplies the last hypothesis of `ordinaryCoefficient`. The
resulting indicators sum to one, so the filtered finite set of generic
indices is a singleton.
