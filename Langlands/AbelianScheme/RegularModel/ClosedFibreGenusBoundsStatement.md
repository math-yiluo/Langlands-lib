# Genus bounds for the reduced closed fibre

Let \(X\) be a regular proper model of a pointed smooth proper geometrically
connected curve \(C\) over the fraction field of a discrete valuation ring.
Let \(Y\) be the special fibre over the residue field \(k\). The associated
numerical type \(T\) is assumed minimal and of genus \(g(C)\).
Write \(h=\dim_k H^1(Y_{\mathrm{red}},\mathcal O_{Y_{\mathrm{red}}})\)
and \(q=g_{\mathrm{geom}}(Y_{\mathrm{red}}/k)\).

`RegularModelClosedFibreGenusBoundsStatement` gives \(Y\) dimension
one and geometric connectedness, gives \(Y_{\mathrm{red}}\) dimension
one, and asserts \(g_{\mathrm{top}}(T)+q\le h\le g(C)\). When both
inequalities are equalities it asserts that \(Y\) is geometrically
reduced and each reduced irreducible component is smooth over \(k\).

For the upper bound, a rational point of the generic fibre gives a
smooth rational point of the closed fibre, and the bound in
Lemma 11.8 is strict when the fibre has any nontrivial multiplicity.
The numerical minimality condition excludes the genus-zero component
of self-intersection \(-w_i\) in the strictness argument.
For the lower bound, take the component of the smooth rational point
first and order the remaining components so every initial union is
connected. Lemma 11.9 adds each component by comparing its first
cohomology dimension and its intersections with the preceding union.

The equality-case assertion uses minimality over an imperfect residue
field. Equality in (11.9.2) by itself gives separability of the
constant field of a component of positive genus. If any component has
inseparable constants, take the last such component in the connected
order. Any later neighbor would meet it in a scheme of degree greater
than one, divisible by the earlier constant-field degree. Equality
in (11.9.3) at that neighbor would then force this to be its only
earlier intersection, of degree exactly its own constant-field degree.
The global functions of that intersection would be the neighbor's
constant field and contain the inseparable field of the earlier
component. This contradicts the choice of the last inseparable
component. It consequently has just its one earlier intersection,
of degree its constant-field degree, and has genus zero. The
multiplicities are already one by equality in the upper bound, so the
intersection matrix relation makes this component a \((-1)\)-index.
Minimality excludes it. With separable constants the rest of the
equality argument makes each component smooth. With multiplicities
one and smooth components their scheme-theoretic union is
geometrically reduced.

The source is the Stacks Project, *Semistable Reduction*, version
`ed88ff78`, literature ID `stacks-project-ed88ff78-semistable-reduction`,
SHA-256 `4e0302b02650015a5dae9fb1abb49656feb41326a66294098daecc736ea87b0c`.
The closed-fibre properties are in Situation 9.3 and Lemmas 9.2 and
9.7 (pp. 35–38). Lemmas 11.7–11.10 (tags 0CE8, 0CE9, 0CEA and 0CEE,
pp. 43–45) are the genus estimates and the equality calculation.
The geometric genus comparison uses *Algebraic Curves*, version
`ed88ff78`, literature ID `stacks-project-ed88ff78-algebraic-curves`,
SHA-256 `c4e3d4c0fc533a3d46ce07c1bd6ec49f03e02c131da30ed275ada4bc9f82c030`,
Lemmas 18.1, 18.4 and 18.5 (tags 0CE1, 0CE4 and 0CE5, pp. 38–39).
