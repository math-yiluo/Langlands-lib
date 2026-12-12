# Ordinary compact germ descent with compatible lower measures

Let \(K/F\) be the ambient extension and write the regular generator
as \(\delta y\), where \(y\) is a principal unit. Let \(D=F(\delta)\)
and assume the minimality and tame rank conditions of Howe descent.
`howeFactorizationOrdinaryCompactGermDescent` constructs the lower
centralizer and quotient measures from the upper centralizer Haar
measure. The lower group Haar measure gives the standard maximal
compact subgroup mass one.

The proof applies `howeFactorizationCompactGermDescent` to the bottom
intermediate field and the trivial character. Its integral
degree-one basis supplies the lower restriction, and the degree-one
identities put the lower group at rank \([K:D]\) in the compositum
presentation. The two germ expansions then have character one.
The signed Adams substitution uses the residue degree of \(D/F\).
[Waldspurger (1991), §§VII.2 and VIII.1](https://doi.org/10.4153/CJM-1991-049-5)
