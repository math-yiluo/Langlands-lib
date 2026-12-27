# The unipotent coordinate of a central translate

This is a step in the rational calculation for Arthur, *A stable trace
formula II. Global descent formulas*, §1, (1.4), and §2, Corollary
2.2(a), (2.8). It uses the proper term in the recursion of *A stable
trace formula I. General expansions*, §7, (7.3)–(7.4).

`InvariantTerm.CentralPresentation` specifies transport of bases and
proper auxiliary data from the chosen descendant setting to the ambient
one. Its two coefficient families must be the indicated entries of
one solution. The shift on the ambient setting is translation by a
bounded rational central point whose value on the component is the lift
used in the Jordan decomposition. The regular germ on an ambient test
must agree with the descendant germ obtained by translating the test
and pulling it back by the test isomorphism.

`label_of_evaluation` detects an admissible ordinary label among all
ordinary labels. Two distinct parts can be separated by local variation
on a pair of indices, and within one part the basis is injective.
`EllipticTransport.shift_unip` first detects a unipotent label by an
admissible test. Its transported evaluation is nonzero and hence the
transported label is admissible. Equality of the translated evaluations
now suffices for equality of labels.

`jordan_test` obtains this equality of evaluations from the germ
condition, using the definition of the transported distribution. Thus
`coordinate_eq` identifies the image of the unipotent coordinate with
the translate of the original label. When the ambient group is
non-quasi-split, `nonquasi` applies central covariance at that label and
compares the proper sums across the two settings. This gives the
coefficient at the specified coordinate. It requires the invariant
form hypothesis of `CentralTransfers` and makes no identification of
the two invariant coefficients across presentations.
