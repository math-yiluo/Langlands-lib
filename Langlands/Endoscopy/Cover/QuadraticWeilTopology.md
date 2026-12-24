# Topology and continuous choices for the elliptic SL₂ comparison

For a nontrivially normed field $F$, write $E=F[\omega]/(\omega^2-d)$.
Use the finite-dimensional module topology `extensionTopology` on $E$.
The crossed product `Relative d u` carries the topology of
$E^\times\times\{1,-1\}$ via `NormalizedTwoCocycle.Extension`. The sign
coordinate is discrete. Each of its two actions on the units is continuous,
by `extension_units_star_continuous` for the negative sign. The defining
two-cocycle is continuous on its discrete domain. This gives
`relative_topologicalGroup`, and the open parity kernel is the preimage
of $1$ under the continuous projection. Both the lift of the units and the
Weyl section are continuous.

Assume characteristic zero and $d$ nonsquare. `topologicalChoice` specializes
`weilChoice` to this topology and a continuous unit character $\chi$. For
$\chi$ satisfying `IsChi`, the ambient matrix homomorphism is continuous
since it multiplies the torus image of $\chi(x)^2$ by the Weyl section,
with $x$ the unit coordinate. The comparison parameter is continuous
after evaluation at each cocharacter $n$, since the result is
$(\chi(x)^2)^{-n}$.

For $u$ outside the norms and under `LocalClasses d`, `topologicalChoice_spec`
verifies the choice and comparison, continuity of both the field and Weil
characters on the required subgroups, and base change. For the last step it
transports the dual action to parity and uses `relativePair_apply` on the
Hilbert map. These are the inputs to the calculation of Langlands and
Shelstad, *On the definition of transfer factors*, §§1.1, 2.5–2.6 and 3.5.
`topologicalChoice_agrees` applies `relativeChoice_agrees` to conclude the
pinned and weighted Labesse–Langlands comparisons for an absolute value
$v$ and a normalization $L$ with $L^2=\operatorname{normWeight}_d(-1)$.
