# Matching stable labels through auxiliary choices

In comparing two presentations of a stable Levi term in the elliptic
recursion of Arthur, *A stable trace formula I*, §§7 and 10, a common
central extension can give two maps in the same direction. This
module constructs comparisons in both directions for a single change
as in *A stable trace formula II*, §2.

`StableLeviLabel.Matching` records a bijection of occurrences and a
recursive comparison of each matched pair in each direction. It
admits inversion, composition and restriction to corresponding
subsets. Thus two matchings into one family can be composed after
inverting the second one.

`CoefficientCase.identityLabel` gives the whole family at the identity
part on a quasi-split group. For a selection in an elliptic transport,
every source test has a scale-one match given by the test isomorphism.
The common settings and the transported proper coordinates identify
the relevant child labels in the resolved system. This proves
`Selection.reverse_related` by reversing the change of tests.

`EllipticTransport.matchIdentity` uses the measured fibre equivalence.
Each stable elliptic index at the source determines a selection, with
admissibility on both sides supplied by the identity parts. The two
comparisons are the direct comparison on that selection and the
reverse comparison above. In addition to the hypotheses on measures
and tests of `measuredFibre`, this uses the equality of invariant
elliptic forms on admissible tests. Restrictions concerning the
factorization of an image at added places are separate.
