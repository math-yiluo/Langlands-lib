# Transporting the relative Hasse kernel

`lieClassCount` fixes the torus \(T\) and its inclusion \(i\) at the stable
base \(X\). The proof of `compare_relative` uses the quotient \(q:G\to D\)
by the derived subgroup supplied by `regularTorusQuotient`. On the Hasse
kernel of \(G\), the only class mapping to the neutral class is the neutral
class. If another map \(i':T\to G\) satisfies \(q i'=q i\), functoriality
therefore makes the two relative kernels the same subtype up to equivalence.

Choose the rational lift `b.out` of an adelic orbit and let \(Y\) be its
vector. It is stably conjugate to \(X\). Regularity at \(X\) follows from
its toral centralizer, so `regular_of_stable` gives a torus \(U\) representing
the centralizer at \(Y\). By `stableTransport`, an isomorphism \(T\simeq U\)
gives a new inclusion \(i'\) representing that same centralizer, with the
same composite as \(i\) into every commutative quotient of \(G\).

Apply `lieHasse` at \(Y\) using \(i'\), then compose its bijection with
`compare_relative`. Finally `regularClassCount` applied to `torusShaDuality`
at the original torus gives the character parametrization and both numerical
formulas. Only the last formula uses ellipticity.
