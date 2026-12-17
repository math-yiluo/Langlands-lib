# From markings of fixed points to the regular Harris count

`regularFibreClassification_of_reverse` proves the regular fibre
classification from `MarkedFrameReverseStatement`. The argument separates
the choice of isogeny class from the parametrization of points in that class.
This is the regular Harris specialization of the two steps in Kottwitz,
*Points on some Shimura varieties over finite fields*, JAMS **5** (1992),
§§16–18, pp. 429–440.

## The fibre over a regular class

Fix the Hecke label, the test datum and a regular elliptic class.
`regularFibreEquiv_of_parity` treats empty local support and, on the
support, parametrizes the changes of reference using the Hasse invariants.
For the even degree case we supply `fixedPoint_finiteParity` at this same
test datum, place and class. Thus the remaining problem is to describe
each isogeny class arising from a change of reference.

Let $X$ be the changed virtual object. Its realization gives the two
matches. `MatchesAway.comparison` supplies the away comparison. At $p$
the period in the match is indexed by the geometric Frobenius exponent.
`traitCMTriple_period` identifies this index with the period of the test
extension. The private lemma `comparison_of_periodExtension` substitutes
the equality of indices and applies `MatchesAtP.comparison`. This leaves
the field, Frobenius and representative unchanged and gives a comparison
over `T.extension` with `fixedPointDieudonne v`.

Use the primitive Dieudonné source over the algebraically closed geometric
residue field and choose its coherent duality. With the same $X$ and the
same two comparisons, `markedFrameRealization` gives a marked point for
each pair of conjugators, and the reverse hypothesis gives a pair of
conjugators marking each point. `MarkedFrame.isogenyClassEquiv` uses the
change of reference and these two existence statements to identify the
points with the level orbits. Both directions use the Hecke argument
`(MulOpposite.op g⁻¹).unop⁻¹`.

## The count

`regularCount_of_reverse` takes the reverse hypothesis, the division
hypothesis and absolute irreducibility. Applying `finite_of_isIrreducible`
over the algebraic closure of the coefficient field supplies finite
dimensionality. We can therefore apply `regularCount_of_classification`
to the classification just proved. This gives the full regular statement,
including finite support, with the ambient Hasse factor outside the sum
and the relative factor in each summand. The tame and extension
hyperspecial subgroups retain their respective mass-one normalizations.
This last step uses the Library's form of the summation in Kottwitz,
§19, (19.2)–(19.5).
