# Global transgression

For the final map of T. Kaletha, *Global rigid inner forms* (2018),
§3.6, (3.18), take abelian coefficients $G$ with Galois action. For a
global extension $E$ with band $P$, write $[E]$ for its continuous
class. The map `transgression E` on invariant homomorphisms $\phi:P\to Z$
is the image of $[E]$ under the composite $P\to Z\hookrightarrow G$.
The subgroup $Z$ is viewed inside $G$ on geometric points.

`BandH2.push` works with any locally constant equivariant
homomorphism $f:P\to G$. It applies $f$ to a continuous normalized
factor set. The result is locally constant, and applying $f$ to a
continuous comparison cochain between two representatives gives a
locally constant comparison cochain. Applying another equivariant
coefficient map gives the same class as pushing along the composite
by `BandH2.map_push`.

Suppose $f$ factors equivariantly through $P_i$. Equality of the
images of two band classes at $i$ gives a comparison cochain there.
Composing with $P_i\to G$ gives the required comparison in $G$ since
$P_i$ has the discrete topology. As every invariant homomorphism here
factors through some $P_i$, `transgression_eq_of_finiteImages` proves
that the finite projections of $[E]$ determine the map. This argument
uses no uniqueness assertion about the lift of the finite classes.

For any normalized continuous section $s$ of $E$ with factor set $c$,
`transgression_eq` computes the class as $[\phi\circ c]$. Its vanishing
is exactly the existence of a locally constant cochain $b$ satisfying
$$
\phi(c(\sigma,\tau)) b(\sigma\tau) = b(\sigma){}^\sigma b(\tau).
$$
The splitting criterion in `SectionSplitting` now proves
`mem_range_restriction_iff_transgression`, exactness at the invariant
homomorphisms. This calculation fixes the sign using the left cocycle
law and applies to any global extension, including one representing
the canonical class.
