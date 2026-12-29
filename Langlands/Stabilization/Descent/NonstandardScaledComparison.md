# Changing the scalar in the global test criterion

Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*, vol. 2,
VI.5.6–7, pp. 697–700, compare the two stable unipotent coefficients
on matching Lie tests. The lemma printed at the start of VI.5.7 refers
to 5.5. Its heading and the argument on p. 700 concern the change from
$j_*$ to $qj_*$ in the nonstandard comparison of VI.5.6.
`NonstandardScaledComparisonStatement` gives the reduction on product tests
and their exponential extensions.

Let $V$ contain all infinite places of a number field and let
$q\in\mathbf Q^\times$ be a unit outside $V$. For any $k,d\in\mathbf N$,
$$
  \prod_{v\in V}\sqrt{|q^d|_v}\,|q|_v^k=1.
$$
Consider two comparisons $D,D'$ with the same local pins and ambient
measures. Assume `Scaled` with the same $q$ at every place and
`RegularDimensions` on the second side with the same $k,d$ throughout
$V$. There are bijections $i,j$ of the two test families such that

* the product test of $i(f)$ is the product test of $f$,
* the product test of $j(g)$ is that of $g$ evaluated at $q^{-1}X$,
* $f,g$ match for $D$ if and only if $i(f),j(g)$ match for $D'$.

Fix charts $C,E$ for the two ordinary groups. `E.ScaleInvariant` means
that extensions of a product test and of its pullback by $q^{-1}$ have
equal values under the second identity-class coefficient `System.SA`
in the given Haar coordinates. This is the convention on p. 700 before
the change of variable $b\mapsto b^{-1}$ in (1).

With `E.GermConditions` and this invariance, equality on matches for
$D$ is equivalent to equality on matches for $D'$. Conversely, with
`C.GermConditions` and transfer in both directions for $D$ at every
place, simultaneous equality on matches for $D,D'$ implies this
invariance. The converse is a consequence of testing all matches.
The result leaves the invariance assertion (1) as a separate mathematical
input when passing from one comparison to the other.
