# Common representatives for a restricted shift

`diagramRepresentatives` proves
[`DiagramRepresentativesStatement`](DiagramRepresentatives.md) for
`DiagramRestrictedShift`. The common representatives and their refinement
correspond to Waldspurger, *À propos du lemme fondamental pondéré tordu*,
§5.4, pp. 153–154, (3)–(6). The argument uses the Weyl action only through
[`diagramRestrictedClasses`](DiagramRestrictedClassesProof.md).

That theorem proves `T.IdentifiesClasses U Zbar`, the first conjunct.
Write $C$ and $B$ for the two covering classes and $j$ and $i$ for the
inclusions on Lie algebras upstairs and downstairs. The theorem gives
$j(C)\subseteq B$ and a transport $Z$ of $\bar Z$ with $iZ$ also a
transport. The shifts $f$ by $Z$ and $d$ by $iZ$ satisfy $i f=d j$.
By [`diagramLeviShift`](DiagramLeviShiftProof.md) applied to `T.small`
and `D`, they give bijections $C\to V$ and $B\to W$ respectively.

Apply [`diagramOrbitRefinement`](DiagramOrbitRefinementProof.md) to
`T.small`. It gives nonemptiness of $V$ by quasi-splitness, the compatible
action, and an equivariant projection $p$ with $p(f(y))=y$. For $x\in V$,
choose $y\in C$ with $f(y)=x$. Then $p(x)=y$, so $p(x)\in C$,
$f(p(x))=x$, $j(p(x))\in B$ and $d(j(p(x)))=i(x)$.

For any base point in $V$, take the family $X$ given by `lieClassPoint`.
The last clause of `IdentifiesClasses` applies to $p\circ X$. Indeed,
$f(C)=V$ and $f\circ p\circ X=X$, so the smaller shifted family is the
one supplied by `diagramOrbitRefinement`. The larger family is
$i\circ X$ by the shift identity, and its class $d(B)$ is $W$.
The same refinement theorem gives both finiteness assertions, injectivity
of the transporter maps and the representatives of $C$ obtained by
applying the inverse transporters to the projected points.
