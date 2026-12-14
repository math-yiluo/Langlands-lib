# Outside Hecke words on the labelled quotient test

`tameWordOperator` acts on the automorphic $L^2$ space. It uses the
normalized tame splitting at every finite place outside the selected set
$V$ and the Haar measure for the corresponding topology. Its arguments
include the chosen local elements $\varpi_w$. A word specifies a finite
ordered product of standard Hecke operators or their adjoints, with each
letter specifying the place, the standard index and the adjoint choice.

`traceTest_spectrum` applies this construction to the labelled test $T$
from `KPTraceTest`. Take a decomposition of the discrete part into
pairwise orthogonal irreducible subrepresentations. Assume the joint-level
Hilbert–Schmidt condition, the first Mezo assumption in rank $r+1$ with
$r>0$, bicontinuous completion identifications, and uniformizers giving
standard generators. Then there are parameters for the summands such that

* each standard scalar is bounded uniformly on summands of nonzero
  diagonal trace weight, for its fixed place and index,
* for every word $l$, the sum of the diagonal weights times the word
  evaluations converges to the trace of `tameWordOperator` for $l$
  composed with $T$,
* on that support, membership in each prescribed cuspidal lift fibre is
  equivalent to equality with the corresponding outside parameters.

The proof uses `traceTest_traceClass` to obtain trace class and
`traceTest_range` to obtain the genuine discrete image and all the
required fixed-vector identities. The result is `tameDiscreteSpectrum`
with these data and the same outside Haar measures used in the operator.
This calculation concerns the covering side alone.
