# Extending the induction identity to reducible pairs

`TraceImage.InductionExtensionStatement` isolates an issue in the restriction
of trace forms along a measured Levi chart $Q$ from $N$ to $M$. Both
characters are admissible and the field has characteristic zero. The linear
map $I$ on distributions satisfies `IsInduction Q I`, which specifies its
values on the imaginary twists of tempered pairs with irreducible ordinary
representation. The conclusion requires the same identity
$$
 I(\tau.\mathrm{traceAt}(d,s))=\mathrm{inducingTrace}(P,s)
$$
for every `TemperedOmega` pair $\tau$ of $N$, in every full lattice chart
$d$ in universe zero, for every compact picture $R,P$ satisfying
`SameRestriction` and `Induces`, and at every imaginary parameter $s$.
The representation universe is arbitrary. No dimension inequality is needed
in this formulation.

This is an internal extension of the defining identity in `TraceImageDescent`.
It allows an induced representation, possibly reducible, to serve as the
input to the next induction in `InductionRestrictionStatement`. The diagonal
resolution used in `InductionGenerationSpan` suggests resolving both traces
simultaneously, by lifting the same maps to sections.
