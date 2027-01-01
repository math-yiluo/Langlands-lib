# Connected comparison on the span of ordered product tests

`LateCutComparisonStatement` combines the two kinds of stable terms used in
Arthur, *The Endoscopic Classification of Representations*, Lemma 7.3.2
and (7.4.7)–(7.4.8), and Mok, *Endoscopic classification of representations
of quasi-split unitary groups*, arXiv:1206.0882v5, (8.4.1)–(8.4.3).
It expresses the comparison on pairs of a source test and its list of
unshifted values, allowing sums of products to use several levels.

Fix the assembly $A$, its globalization $\Gamma$, an ordinary `HeckeSetup`
$M$ and global pair signs $h$. For an expansion of this system let $C'$
be its stable class expansions. `CutComparison` for $(f,T)$ uses a single
level containing the required places and realizing $f$. At that level
assume `BlockLifts.Classified` for a family covering all active data and
having active original datum. Give a matched transfer of $f$ to each
datum in the family, with these conditions.

* The original transfer satisfies `PrincipalClass` at $T(0)$, as in
  [LateLiftMatching](LateLiftMatching.md). This includes the two-sign
  comparison in the unitary case.
* Each other transfer is symmetric for its specified symmetries and has a
  `ClassProduct` and `CutLifts` as in [LateCutValues](LateCutValues.md).
  At each lift its value is $T$ evaluated on the image of the ordered
  cut under `barCut`.

The first conclusion gives `StableTest` for this pair. There is no
hypothesis on the pointwise local character identities at the distinguished
place. In particular the values are prescribed at the outset. The statement
does not derive their independence of a choice of local matching.

For the second conclusion take `OrdinaryAverage` $O$ for the same system
and signs, hence in particular a trace and the evaluation on stable tests.
`cutSpan` is the complex span of the above pairs using $O.C'$ throughout.
The same coefficients must combine both the source tests and all the
coordinates of the values. For any $(f,T)$ in this span put

$$
 v=\frac{m}{|\mathcal S|}\sum_{y\in\mathcal S}\epsilon(y)T(s_\psi+y),
$$

where $\psi$ is the embedded parameter of the assembly, $\mathcal S$ is
`Late.components`, $m$ is `Late.orbitCount`, and $s_\psi$ is `Late.arthur`.
Then the Hecke component of $O.C$ at $\psi$ on $f$ equals $v$. The series
of characters on the corresponding discrete fibre, weighted by their
discrete multiplicities, has sum $v$. This is a linear extension of the
comparison on generators. It asserts neither the existence of the required
expansions and lift data nor a new transfer at a common level for every
linear combination.
