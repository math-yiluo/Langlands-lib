# Geometric points of the refined quotient

For the residual action in Ngô, *Le lemme fondamental pour les algèbres de
Lie*, Publ. Math. IHÉS 111 (2010), Proposition 4.15.1, p. 85, the local
lattice is chosen using a finite field of definition. The comparison with
the global Picard factor uses the resulting quotients over the algebraic
closure. Here is the calculation for a framed target and given coordinates
on the original group and space.

For $b:\operatorname{Spec} K\to S$, `OrbitReduction.liftPoint` identifies
points over $b$ with rational points of the pullback to $K$. This is the
pullback adjunction with a change of test by the identity on
$\operatorname{Spec} K$. The group version `liftGroup` is multiplicative.
`liftGroup_comp` and `liftPoint_act` give compatibility with homomorphisms
and actions.

Over an algebraically closed $K$, `OrbitReduction.localQuotient` starts
with equivariant coordinates $e:L\simeq G(K)$ and $i:A\simeq X(K)$,
a rigidified representation $W$ for a parameter with a mark and smooth
commutative group, and a homomorphism $m:Q\to W.\mathrm{group}$.
It forms the point maps into $Q(K)$ and $Y(K)$ required by
`ResidualProduct.LocalQuotient`. Surjectivity follows by lifting through
the étale surjections. Equivariance holds by the defining diagram of
`OrbitReduction`. The unique kernel transporter between any two lifts
proves transitivity in each fibre and, by comparison with the identity
transporter, freeness.

Now let $S$ be the spectrum of a finite field and let $R$ be a
`LatticeReduction.GluingRefinement` for $f:G\to E$. Assume $G$ and $X$
are locally of finite type and the original geometric stabilizers are
quasi-compact. Use `geometricReduction` for the pullback of the refined
quotients. Given a homomorphism $j:E_K\to W.\mathrm{group}$,
`geometricGluing` composes the pulled-back descended map with $j$.
`geometricQuotient` uses $e$ and $i$ on the original points over $b$,
with the original action, to construct the local quotient over $K$.
`geometricQuotient_glue` says that on an element $l$ its group projection
followed by gluing equals the lift of $f(e(l))$ followed by $j$. This
uses naturality twice and the defining factorization of $f$. Identifying
this last expression with a specific glued torsor and constructing the
local coordinates remain applications of the calculation.
