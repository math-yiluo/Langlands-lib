# The constant term of the Kazhdan–Patterson Eisenstein series

`kpEisensteinConstantTerm` proves `KPEisensteinConstantTermStatement`. It
identifies the iterated block-average constant term with the finite Weyl sum
and proves absolute integrability of each specified intertwining integrand.
The formula is Proposition II.1.2 in Kazhdan–Patterson, *Metaplectic forms*,
printed pp. 109–110. [Kazhdan–Patterson](https://doi.org/10.1007/BF02698770)

The adelic projection is a local homeomorphism onto the locally compact
adelic general linear group, so the cover has compact neighborhoods. Its
central kernel is killed by `n`, and the canonical upper unitriangular
splitting is continuous and agrees with the rational splitting and every
block lift. Membership in `kpEisensteinSections` gives continuity and
invariance under the lifted block radicals.

The proofs of rational Borel invariance and compact-uniform absolute
convergence supply the remaining hypotheses of
`borelConstantTerm_genuineEisensteinSeries`. That theorem identifies the
iterated block average with the full unitriangular domain integral and
reindexes the sum by the rational Bruhat cells. The fundamental box is
contained in a compact set of unitriangular adelic matrices, and the
summable norm bounds on the image of this compact set under
\(x \mapsto x g\) (with the canonical lift of \(x\)) give a finite
integral of the absolute periodization in each Bruhat cell. This
justifies the single-cell unfolding.
The measure in each resulting Weyl integral is transported to the given
inversion-entry product measure, which gives the exact integrands and
integrals in the statement.
