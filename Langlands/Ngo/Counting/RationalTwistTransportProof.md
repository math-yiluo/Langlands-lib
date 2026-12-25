# Proof of rational conjugacy under change of twist

`rationalTwistTransport` proves `RationalTwistTransportStatement`, the
group formulation of the change of centralizer and independence of choices
in Ngô, *Le lemme fondamental pour les algèbres de Lie*, proof of
Proposition 8.2.5, p. 145.

Two solutions of the same twisted Frobenius equation have a ratio fixed by
\(\rho\) (the private lemma `fixed_difference`). Since \(T\) is
commutative and \(f(a)\) is fixed by \(\sigma\), \(t(f(a))b\) solves the
same equation as \(b\). Descend the ratio \(b^{-1}t(f(a))b\) along \(i\).
Injectivity of \(i\) gives the homomorphism laws and uniqueness (the
private lemma `descend_action`). If \(t\) is injective, cancellation and
injectivity of \(f\) give injectivity of this homomorphism.

The private lemma `lift_change` translates equality in the coinvariants.
Lift the element of \(P\) expressing equality of the two classes to some
\(y\in T\). The error
\[
k=z^{-1}z'(y\sigma(y)^{-1})^{-1}
\]
lies in the kernel of \(\kappa\), which is the integral subgroup \(V\).
The Lang condition of the Frobenius model for \(T\) gives \(c\) with
\(k\sigma(c)=c\). Replacing \(y\) by \(cy\) gives \(yz\sigma(y)^{-1}=z'\)
exactly. Conversely, this last equation implies equality after mapping to
the coinvariants.

Now \(t(y)b\) solves the equation for \(z'\). Descend its ratio with
\(b'\) to get \(h\) such that \(t(y)b=b'i(h)\). Commuting \(t(y)\) with
\(t(f(a))\) and applying the two defining equations for the descended
homomorphisms gives \(d'(a)h=h d(a)\) by cancellation and injectivity
of \(i\). The converse direction of the criterion keeps only \(y\).
