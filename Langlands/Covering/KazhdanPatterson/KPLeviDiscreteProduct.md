# Global parameters from discrete Levi blocks

Consider a decomposition of $r+1$ coordinates into $k>1$ nonempty blocks
of sizes $m_i+1$. For each block, `KPDiscreteLeviBlock` specifies a cover
of the corresponding rank, a nonzero finite invariant quotient measure
and a genuine discrete summand. The field, covering degree, choice of
primitive roots hypothesis and twist are common to the blocks. The
measures and the remaining cover data may vary.

`KPDiscreteLeviBlock.parameter` takes the local tame parameter on the
summand with the Haar measure used in `KPTraceCoverData.tameSystem`.
Consequently, on the complement of any finite exceptional set containing
the places that are not tame, a choice of uniformizers gives a
`KPGenuineBlockSystem` under Assumption 1 for the block. The agreement
of parameters in `KPDiscreteLeviBlock.genuine` is definitional.

The local hypothesis `KPTraceCoverData.HasLeviEvaluation` takes one
spherical line per block. It requires an admissible ambient representation
with a spherical line and the stated central character. Its parameter is
read on this line, and a normalized coefficient must be a product of
normalized block coefficients in the sense of `HasKPLeviProduct`. This
permits a reducible ambient representation. Given a bicontinuous
identification of completions and standard generation in each block,
`HasLeviEvaluation.eulerPolynomial` applies the discrete block coefficient
comparison and `kpCoverStandardParameter_levi_eulerPolynomial` to identify
the ambient Euler polynomial with the product of the block polynomials.

`KPTraceCoverData.eventually_leviEvaluation` shows that if this evaluation
can be constructed almost everywhere for arbitrary choices of the lines
and uniformizer, then one can obtain all local witnesses simultaneously.
Use `eventually_line` for each of the finitely many discrete summands.
The uniformizer supplied by the same $p$-adic presentation of the local
field yields the standard generators in every rank by `of_padic_data`.

`KPLeviParameter.of_discreteBlocks` needs only the existence of the local
witnesses almost everywhere. Enlarge the exceptional set to include all
places where the local conclusion fails and choose the uniformizers on
its complement. The injection of each block's coordinates into the
ambient coordinates bounds its size by $r+1$, so the ambient Assumption 1
implies the one for each block. The resulting genuine systems satisfy
`KPLowerBlockProduct` by the local calculation, giving the second
alternative of `KPLeviParameter`. This is a criterion for the parameters
of proper traces. It assumes the discrete blocks and the local product
evaluations and does not construct the underlying global induction.
