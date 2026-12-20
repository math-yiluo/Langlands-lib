# Tame characters at the diagram root representatives

The explicit product in Mœglin–Waldspurger I.2.2, pp. 32–33, uses one
character at each representative. For symmetric roots we use the quadratic
character of Kottwitz–Shelstad, *On splitting invariants and sign
conventions in endoscopic transfer*, §3.4, p. 7, and preserve the
unramified choice of Mœglin–Waldspurger I.6.3, p. 164, when available.

`Symmetric.signAut` is the involution on the field of the root induced by
any Galois element reversing its sign. This is well defined by
[the calculation with two reversals](DiagramRootInertia.md).
`NormCharacters` supplies, for each symmetric representative, a continuous
character of the fixed multiplicative subgroup whose kernel is the image
of $u\mapsto u\tau(u)$ for this involution $\tau$.

`NormCharacters.extend` applies [tame extension](TameChi.md) over an
ultrametric splitting field with $\lVert p\rVert<1$ and $p$ an odd prime.
At asymmetric representatives it takes the trivial character. `roots`
combines any such extensions with the dual point and two systems of
denominators, assigning value zero to the characters at zero. The
resulting characters are tame and trivial on nonzero elements at
asymmetric representatives.

By `mem_ramified_iff`, a character is ramified precisely when the root is
symmetric and there is a fixed unit of norm one in the metric which is
outside the image of the quadratic field norm. This follows from the
kernel description and preservation of triviality on units by the
extension. In particular, suppose that every fixed unit of the valuation
ring is a norm at symmetric representatives whose signs are distinct
under inertia. Then all ramified representatives admit a reversal in
inertia. With the sign rules for the original denominators and the
active Lie denominators, `ramifiedData` gives the hypotheses on the
[ramified product](DiagramRamifiedRoots.md). Inversion of the character
holds for every reversal by independence of the involution.
