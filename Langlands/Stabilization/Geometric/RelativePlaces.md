# Relative heights at the places of geometric splitting

Arthur, *A stable trace formula III. Proof of the main theorems*
(`arthur-stable-trace-formula-III`), §2, pp. 23–24, uses
$V_{\rm fin}(G,M)$ in (2.8) and (2.9). For a Levi inclusion
$i\colon M\to G$ the two relative spaces there are kernels. In the
group-scheme model `HeightSpace H` is
$\operatorname{Hom}_{\mathbb Z}(X^*(H),\mathbb R)$ with the characters
defined over the given base. The map `ambientHeight i` sends $x$ to
$\chi\mapsto x(\chi\circ i)$. Its kernel `relativeHeight i` is
$\mathfrak a_M^G$.

For a change of base $b$, `projectHeight b H` evaluates the new height
on the base changes of the old characters. Restriction commutes with base
change by `rationalCharacters.baseChange_characterRestrict`. Applying
the new height to that equality proves `ambientHeight_projectHeight`,
so the height projection restricts to `projectRelative b i` on the
kernels. These constructions make sense for arbitrary homomorphisms.
The application to a group scheme over a number field uses the actual
completion at $v$ and the base change of the same inclusion.

`geometricPlaces V i` selects the finite places in $V$ where this
relative map is bijective, the isomorphism criterion on p. 24.
`mem_geometricPlaces` unfolds this filter. For a surjective relative
map between finite dimensional spaces this is equivalent to the equality
of dimensions on p. 23 by `projectRelative_bijective_iff_finrank_eq`.
The forward implication uses the linear equivalence of a bijective map
and the reverse uses injectivity of a surjection in equal dimensions.

Even without finite dimensionality, for a surjection the criterion is
equivalent to vanishing of its kernel. Thus
`exists_ne_zero_of_notMem_geometricPlaces` obtains a nonzero vector
in that kernel at an excluded finite place of $V$, the alternative on
p. 25. Surjectivity is an explicit hypothesis in these comparisons.
The module neither proves it for all Levi inclusions nor identifies
different components of a $K$-group.
