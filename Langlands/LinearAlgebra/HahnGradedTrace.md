# Graded traces with Hahn series coefficients

Given a complex vector-space basis with a real degree function whose sublevels are
finite, `hahnGradedTrace` forms a Hahn series from the diagonal coefficients of an
endomorphism. Each coefficient sums the entries in one degree, with a prescribed
multiplier on each basis vector. The support is well-founded because a descending
sequence would lie in one finite sublevel.

Suppose each nonzero matrix coefficient of an operator shifts the degree by the
same amount and scales the multiplier by the same scalar. To compare the traces
of its products with a second operator in either order, expand the matrix products
on the two degree fibers. The sums are over a finite rectangle. Exchanging the two
sums gives `hahnGradedTrace_mul`, with the change in degree and multiplier encoded
by multiplication by a single Hahn monomial. This is the ordinary cyclic trace
calculation applied coefficient by coefficient.
