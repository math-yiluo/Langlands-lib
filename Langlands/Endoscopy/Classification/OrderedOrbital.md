# Rational coordinates for the ordered orbital equations

`LocalGroup.OrderedOrbits.OrderedOrbitalStatement` compares the conjugacy
rows in [OrderedLevi](OrderedLevi.md) with the raw equations in
[Transfer.Matching](../Transfer/Matching.md). It is an internal comparison
for a single occurrence of `SimultaneousTransfer.LocalMatching` in
characteristic zero. The transfer factor convention comes from that
occurrence. For the auxiliary factor and its character transformation law
see Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*,
vol. 1, I.2.1, p. 28.

## Identifying the terms

`Classes` maps the strongly ambient-regular indices $\delta$ upstairs
onto the indices of the ordered equations. At each $\delta$ it identifies
the source list with the chosen transversal of the rational matches,
possibly empty. It also identifies the **product** of the two target
lists with the chosen transversal in the stable class upstairs. A unit
$c_\delta\in\mathbb C^\times$ accounts for a common change of scale of
one equation.

`Classes.SourceTest` compares the packet test $f$ with a rational test $u$.
For each source term it requires a measure-preserving measurable
equivalence from the packet quotient to the rational quotient by the
full twisted centralizer. Under this equivalence the weighted integrand
of the packet term equals
$$
 c_\delta\,\Delta_{\rm raw}(\delta,p)\,
   \operatorname{weightedOrbit}_{p,\omega}(u).
$$
Here `Transfer.rawFactor` includes the twist constant and the quotient of
square roots of discriminants. `weightedOrbit` uses the source twisting
character and its convention for descent to the quotient.

`Classes.TargetTest` compares a test $k$ on the ordered product with an
auxiliary test $v$ of the prescribed central character. Each pair of
packet quotient measures is s-finite. A measure-preserving measurable
equivalence takes their product to the auxiliary orbit quotient
downstairs. The value of $k$ at the two conjugates, multiplied by the
two packet weights, equals $c_\delta$ times the restriction of $v$ to
the lifted orbit. These two test conditions are pointwise and allow
the equivalences to depend on the tests.

## Comparison

The two packet distributions at the image of $\delta$ evaluate to
$$
 c_\delta\sum_{p\in R_\delta}
    \Delta_{\rm raw}(\delta,p) O_p^{\alpha,\omega}(u),
 \qquad
 c_\delta\sum_{q\in T_\delta} O_q^{\rm aux}(v),
$$
respectively. The second assertion concerns arbitrary Schwartz–Bruhat
tests on the product. The character of the central extension only enters
through the auxiliary data.

Consequently `Transfer.Matches` implies ordered matching. For the converse
the statement assumes `Transfer.MatchingStatement`, which relates these
chosen raw sums to the normalized equations and accounts for all choices
of transversals. The class identifications and the two comparisons of
integrands are hypotheses. Neither the existence of a matching test nor
the absolute normalization for a specific packet embedding follows from
this statement.
