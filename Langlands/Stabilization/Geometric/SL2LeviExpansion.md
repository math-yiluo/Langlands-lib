# The split rank-one specialization of Theorem 10.1

`SL2LeviExpansionStatement` applies Arthur, *A stable trace formula I.
General expansions*, §10, (10.3), (10.4) and (10.9), pp. 131–136,
to the diagonal torus \(M\) of split \(SL_2\) over a number field.
The specialization and the numerical orbit check are derived here.

`SL2LeviData` identifies the component groups and the Levi embedding
by isomorphisms commuting with `SpecialLinear.BinaryUpper.diagonalInclusion`.
It requires trivial central data, expressed by the singleton condition on
the functor of points of \(Z\) and the trivial adelic character. The
Levi inherits these data by the central identification. The input
lists have the diagonal torus as the only proper Levi and no proper
elliptic datum for the torus. Its Weyl action is the singleton action
of the actual rational normalizer modulo the diagonal torus. These
identifications of the lists and action, the quasi-split hypothesis
and the inputs of `GeometricLeviExpansion` are premises of the
specialization.

For a fixed test \(f\), `orbital` is the sum of the endoscopic orbital
coefficients against the weighted values on \(M\). `transferred` is
the identity-datum coefficient sum against their transfers by (6.4).
`stable` uses the local stable weighted distributions on that datum.
The first two expressions agree. In (10.3) the proper Levi contribution
is \(\tfrac12\,\texttt{orbital}(f)\), and in (10.4) it is
\(\tfrac12\,\texttt{stable}(f)\). The order of the rational Weyl
group is two. Both label sets for the identity pair have size one,
and each of the group, Levi and extension coefficients of the pair is
one. Thus the ambient Weyl factor supplies the half in the identity
contribution. Subtracting it leaves zero on this orbit.

No local stability of the ambient group is needed to isolate the sole
torus datum. With the additional smaller-group input that the matched
auxiliary traces equal their orbital parts, the two torus expressions
`transferred` and `stable` also coincide. This last input is the
smaller expansion with empty proper Levi sum for the elliptic tori.
