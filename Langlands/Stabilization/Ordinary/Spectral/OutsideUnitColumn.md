# The discrete column on an outside-unit test

Arthur, *A stable trace formula I*, §7, pp. 98–101, (7.7)–(7.12),
uses the proper endoscopic sum and, for a quasisplit target, a
principal contribution. In §8, pp. 112–113, (8.12)–(8.15) and the
subsequent discrete distributions, the restriction to a level sums
over outside parameters. This module gives a criterion for the
diagonal identity in `OrbitRows.Induction.Placement` by evaluating
the two expansions of a single infinitesimal slice.

Fix the target spherical pairs `Q`, a level `M` of the adelic site,
and a label \(y\) of the enlarged representation space. A `UnitTest`
specifies \(\nu\) and a test at `M`. All coordinates in the sets
`Q.pairs y c` must lie over \(\nu\), and these sets must be disjoint
as \(c\) varies. At this slice the character values on the test
extended by `AdelicDiscrete.extend` are one on the union and zero
elsewhere. This condition includes the additional coordinates of
the extension. It imposes no vanishing condition at other
infinitesimal characters.

`UnitTest.pair_sum` uses the lower stable expansions and character
compatibility through `Lower.assembled_expansion`. Projecting the
disjoint union of the pair sets to the index at \(\nu\) is injective.
The omitted terms vanish by the test condition. After reindexing,
the summand is exactly the assembled coefficient. Summability on
the disjoint union gives the inner sums and then
\[
  \sum_c Q.\mathrm{pair}(y,c) = I^{\mathcal E}_{t,\mathrm{disc},\nu}(x)
\]
where the right side denotes `endoscopicSlice` evaluated at the
extended test \(x\). The proof does not use equality of the
assembled and ordinary coefficients.

`Retained` identifies the finite datum set with a finite set of
proper classes together with a single principal datum when the site
is quasisplit. It specifies the global \(\iota\) weights and principal
weight one. `UnitTest.Matches` requires zero transfer on omitted
classes and, on each retained datum \(j\), convergence of the sum
\(\sum_\phi H.\mathrm{disc}_j(\phi)\Delta_j(\phi,y)\) to the
corresponding slice value. For a proper class this is the grouped
auxiliary residual on the transferred representative with its
shifted parameter. For the principal datum it is the residual at
the target itself.

`Matches.proper_sum` restricts the adelic proper sum using zero
transfer. `Matches.evaluation` splits the finite datum sum and
computes the optional singleton, obtaining the same endoscopic
slice. `Matches.diagonal` concludes that `H.discrete y` is the sum
of the pair coefficients. Applying this for every \(y\) supplies
the diagonal field. Existence of the isolating tests, identification
of the relevant level and retained classes, and the stated transfer
and expansion hypotheses remain separate inputs.
