# The archimedean gamma order of two families of cuspidal pairs

`Langlands.Global.CuspidalPairFunctionalEquation.pairFamilyArchimedeanGammaOrder`
proves `PairFamilyArchimedeanGammaOrderStatement` for all six universe
parameters. For the two finite families in the statement, it identifies the
sums of their archimedean gamma orders at each complex point.
[Statement](PairFamilyArchimedeanGammaOrderStatement.md)

The proof uses `exists_pairFamilyTwistedMatching` to collect the failures of
spherical matching and the finite ramification of the initial characters
into one set \(A\). It uses `exists_pairFamilyTwistDepth` to choose a depth
at each place of \(A\), then `ramifiedTwistIsolation` to choose a single
auxiliary Hecke character \(\chi\) trivial at infinity and nontrivial on the
principal units at the specified depths. The lower family is twisted by the products
\(\eta_j\chi\) and the upper family by \(\chi\circ N_{E/F}\).
[Common twist and comparison inputs](PairFamilyGammaComparison.md)

`exists_pairFamilyComparisonInputs` enlarges \(A\) to a finite set \(B\)
and supplies the product functional equations, grouping the upper factors
by their restriction to \(F\). At every place of \(B\), the two gamma orders
agree by `pairFamilyFiniteGammaOrderMatch`. On \(A\) all constituent orders
vanish by the depth bounds. On \(B\setminus A\) both L-factors match after
twisting and the epsilon factors have order zero.

`globalFiniteGammaComparison` identifies the punctured germs of the two gamma
products over the exceptional set, which consists of \(B\) and all the
archimedean places. Taking orders turns each product into a sum. The orders of
the gamma factors in that set are finite by admissibility, so the common
sum over \(B\) cancels in `WithTop ℤ`.

The fibres of restriction partition the archimedean places of \(E\).
Ungrouping the upper product by this partition and commuting products lets
each constituent be evaluated at its own representative archimedean
place. The `lumpedArch` factors are one at the other places, and the factor
at the representative is
\(\epsilon_\infty(z)L_\infty^\vee(1-z)/L_\infty(z)\), independently of the
character. The engine inputs give meromorphy there. Additivity of
meromorphic order for the two family products gives the sums of the
statement.

This is the first highly ramified comparison in the argument of
G. Henniart and R. Herb, *Automorphic induction for GL(n) (over local
non-archimedean fields)*, Duke Math. J. 78 (1995), Lemma 8.13 and
§§8.14–8.16, printed pp. 179–183, applied to product equations and their
orders at a fixed point. The retained source is
`henniart-herb-1995-induction`, SHA-256
`5e753525048b08007d9605baa9019c8e792512887305ec2e39ae9c3bee6a963e`.
