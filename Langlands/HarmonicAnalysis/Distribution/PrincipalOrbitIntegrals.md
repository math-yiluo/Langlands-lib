# Orbital integrals under averaging along principal fibers

Let \(G,H\) be locally compact, Hausdorff, second-countable groups,
\(Y\) a Hausdorff space, and \(j:H\to G\) a continuous homomorphism.
Let \(S\le G\) and \(T\le H\) be closed with right-invariant measures
\(\mu_S,\mu_T\) whose pushforwards into \(G\) under inclusion and
\(j|_T\) agree. Use Borel structures on the groups, subgroups and
quotients. Assume the four group measures are finite on compact sets
and the ambient measure \(\mu_G\) is left and inversion invariant.
Take compatible quotient measures \(\nu_G,\nu_H\) and a normalizing
function for \(\mu_S\).

Suppose \(b\circ\xi\) is \(\nu_H\)-integrable for every Schwartz–Bruhat
test \(b\) on \(Y\), where \(\xi:T\backslash H\to Y\). For a product test
\(a\) let a measurable function \(f\) on \(S\backslash G\) satisfy
\[
 f(Sg)=\int_H a(g^{-1}j(h),\xi(Th))\,d\mu_H(h).
\]
Then `principalOrbitIntegral_eq` gives integrability of \(f\) for
\(\nu_G\). Its integral equals the \(\nu_H\)-integral of the slice test
\(y\mapsto\int_G a(g,y)\,d\mu_G(g)\) composed with \(\xi\).

The proof uses the finite tensor expansion of a product
Schwartz–Bruhat test. Absolute convergence for every slice test gives
integrability of \((k,Th)\mapsto a(k,\xi(Th))\) against the product of
ambient measure and the slice quotient measure. The normalizing
product measure comparison transports this integrable function to
\(G\times H\). Fubini and the normalizing-function expression for the
ambient quotient give both the ambient integrability and the equality
of integrals.

For a measurable set \(C\subseteq T\backslash H\),
`principalOrbitIntegral_restrict_eq` restricts the integral defining
\(f(Sg)\) to the preimage of \(C\) in \(H\). The resulting integral
over \(S\backslash G\) equals the integral of the first-coordinate
average over \(C\). In the product calculation this restriction
inserts the indicator of \(G\times C\) into the product integrand.

This supplies the transfer of orbital integrals used in semisimple
descent. Harish-Chandra, *Admissible invariant distributions on reductive
p-adic groups* (AMS, 1999), Lemma 3.9, printed pp. 23–25, compares the
orbits in the two groups after pushing forward product tests. The
proof here uses the principal fiber integral and compatible quotient
measures.
