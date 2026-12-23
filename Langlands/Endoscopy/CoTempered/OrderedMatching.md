# Matching on a full twisted Levi

`OrderedMatchingStatement` is a sufficient criterion for the matching
condition in the normalization of the paired extension in Atobe, Gan,
Ichino, Kaletha, Mínguez and Shin, *Local intertwining relations and
co-tempered A-packets* (arXiv:2410.13504v3, §1.10, p. 30). It generalizes
the separation of the GL factor and the residual group in the proof of
Lemma 6.3.1 (§6.3, pp. 106–107) to the cycle coordinates. It is an internal
consequence of the orbital and matching comparisons of `Transfer`, change
of variables and Fubini.

Let $m$ be the residual rational datum and $n$ the full rational datum over
the same nonarchimedean local field of characteristic zero. Let $O,E$
denote the twisted and ordinary cycle orbit families. The residual tests
$u(z),v(z)$ depend on the points of the respective cycle products. The full
tests are $f,h$. Fix a complex scalar $a$ for the relative normalization of
the source. In the application it is the subgroup index ratio.

`Form` records a quotient, its measure and a test-dependent integrand.
`source` uses the full stabilizer, including the character and the raw
transfer factor. `target` uses one auxiliary lift, its downstairs measure
and the auxiliary character restriction. The finite index types are the
chosen rational transversals.

`Charts` requires that for every full regular row there are cycle indices
$\gamma$, a residual row $\delta$ and a common nonzero scalar $c$. On
each side `Splits` gives a bijection from pairs of a tuple of cycle
representatives and a residual representative to the full representatives.
It identifies each full quotient with the product of the corresponding
cycle quotient and residual quotient by a measure preserving measurable
equivalence with s-finite factor measures. The pulled-back full integrand
is the residual integrand evaluated with the slice at the cycle orbit
point, multiplied by the product of cycle weights and by $ca$ on the
source or $c$ on the target. These geometric identifications are hypotheses.

For each $\delta$, suppose the residual raw transfer sum and stable orbital
integral of the slices are Schwartz–Bruhat functions $p,q$ of the respective
cycle coordinates, and that for every $\gamma$
$$
 a\, O.\mathrm{productSum}(\gamma,p)=E.\mathrm{productSum}(\gamma,q).
$$
Assuming `Transfer.OrbitalStatement` and `Transfer.MatchingStatement`,
the conclusion is `Transfer.Matches n.A f h`. In particular the equality
of the full orbital sums applies to all choices of the two transversals.
The criterion neither asserts a spectral identity nor constructs the
quotient identifications.
