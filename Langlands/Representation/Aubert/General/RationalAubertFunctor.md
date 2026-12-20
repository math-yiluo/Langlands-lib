# The Aubert functor on connected reductive rational points

For a connected reductive group over a nonarchimedean local field, fix a
maximal split torus, a generic cocharacter and an order on the simple
relative roots. `aubertReps` uses complex smooth representations of the
rational points with their evaluation topology. `aubertRoots` and
`aubertAssociation` give the simple roots and the equivalence relation
of association on their subsets.

The support categories `rationalAubertSupport` implement the categories
$\mathrm{Alg}(\{I\})$ of AGIKMS v3, Appendix B, §§B.1–2, pp. 157–159.
Association preserves these categories by conjugation. The rational
support sum theorem and association of cuspidal supports of an irreducible
supply the spanning and separation hypotheses of
`supportProperty_decomposition`. This yields `rationalAubertDecomposition`
on all smooth representations, indexed by the association classes.

`rationalAubertFunctor` applies `StandardComplex.assembledSharp` to this
decomposition and the standard rational parabolic family. On each
component it takes the terminal quotient for the corresponding support
degree, as in Definition B.2.2 and Theorem B.2.3(1). The category
construction gives an additive, complex-linear covariant endofunctor.
Finite-length preservation follows from finite-length preservation for
normalized parabolic induction and Jacquet functors, applied through
`canonicalStandardParabolicFiniteLength`. `rationalAubertAction` is the
resulting restriction to the full subcategory of finite-length objects.
It inherits additivity and complex linearity.
