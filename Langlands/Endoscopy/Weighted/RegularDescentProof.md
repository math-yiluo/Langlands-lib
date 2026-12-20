# The strongly regular identity by descent and vanishing

`Langlands.Endoscopy.Weighted.Unramified.regularDescent` proves
[RegularDescentStatement](RegularDescent.md). The alternatives are
assumed separately for each regular generator. The conclusion compares
the two group sums, supplies comparison data for the whole family and
gives `RegularData.OnRegular` and the two evaluations on generators.

First, [inducedRegular](InducedRegularProof.md) gives the family of
comparisons, both evaluation formulas and an equivalence between
`RegularSupportIdentity` for the sums and `RegularData.OnRegular` for
these comparisons. It remains to equate the sums at a fixed generator.
For `Excluded` and `Cancelled`, the respective lemmas `excluded_zero`
and `cancelled_zero` of [RegularExclusion](RegularExclusion.md) give
zero on both sides.

For the compact alternative, write \(J(A)\) for the sum over elliptic
lifts of a diagram \(A\), weighted by their coefficients, of the inner
sums `A.innerValues.value`. The proof uses the following two instances
of [compact Lie descent](CompactLieDescent.md).

* For each node \(n\), `C.expansions` identifies the raw auxiliary
  value with the ordinary Lie expression of `C.node n`. The standard
  and nonstandard identities for that node identify this expression
  with \(J(C.\mathrm{node}\ n)\). `EpsilonValues.sum_eq` rewrites it in
  the form `epsilonDescentSum`.
* The same expansion and the two Lie identities for `C.main` give
  \(\mathrm{transferred}=J(C.\mathrm{main})\).

At each proper lift \(s\) of \(n\), `(C.proper n s).value_eq` identifies
its inner sum with the base inner sum at the child. Thus the node
identities satisfy the hypotheses of [stable lift descent](StableLiftDescent.md).
The stable value at every node is its base inner sum. In particular this
holds at all roots, so `C.endoscopic_eq` transports the outer coefficients
and inner sums to give \(\mathrm{endoscopic}=J(C.\mathrm{main})\).
The two group sums therefore agree.

This follows the vanishing and final comparison in J.-L. Waldspurger,
*À propos du lemme fondamental pondéré tordu*, §§6.1–2 and 6.4–5,
pp. 158 and 173–174 (`waldspurger-2009-twisted-weighted-fl`, SHA-256
`dd496bd6ad951eae5585496abe3d46ecff353f4ba1888c4400ac5ad39cc9a647`).
The compact hypothesis explicitly supplies both Lie identities even
at the recursion nodes, where the article treats the trivial datum
separately. The coefficient correction of *Errata*, §1, p. 1, enters
through the nonstandard identity (`waldspurger-2009-errata-twisted-weighted-fl`,
`Waldspurger--Errata on transfer factors and twisted endoscopy--2009.pdf`,
SHA-256 `a5916708894940f736f7d72b021edac23a0c3e2a255d3c2decc5fcd2924fb2d3`).
The conclusion is conditional on the indicated data and concerns regular
support only.
