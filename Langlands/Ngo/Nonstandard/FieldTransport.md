# Linear transport of geometric fibres

For a condensed $\overline{\mathbf Q}_\ell$-module $N$ on the pro-étale site
of $B$, take two points $b$ and $c$ over algebraically closed fields $K$ and
$L$. An isomorphism $a:\operatorname{Spec} L\to\operatorname{Spec} K$ with
$b a=c$ gives a linear equivalence `fieldTransport` from the fibre evaluated
at $b$ to the one at $c$. This is a derived comparison for the representations
on generic stalks used in Ngô, *Le lemme fondamental pour les algèbres de Lie*,
§7.7, proof of Proposition 7.7.4, pp. 129–131.

The proof uses two coordinate maps on sections of $b^*N$. The first evaluates
the section directly. The second pulls back along $a$ and evaluates the
resulting section. Both are additive bijections by `fieldSectionValue` and
`SectionTransport`. Precomposition with a scalar endomorphism of the unit
acts by the same scalar in both coordinates, since the unit comparison
conjugates the pullback of that endomorphism to the same constant. Comparing
the coordinates yields the linear equivalence with its value prescribed by
`fieldTransport_section`.

`fieldTransport_pull` intertwines pullbacks by endomorphisms over the base
that correspond under $a$. Both composites on sections are pullback along
the same scheme map. For $f:B\to X$, `fieldPull_base` compares evaluation of a
module on $X$ at $fb$ with evaluation of its pullback at $b$. The action of
an endomorphism over $B$ commutes with this comparison by `sectionTransport_base`.
