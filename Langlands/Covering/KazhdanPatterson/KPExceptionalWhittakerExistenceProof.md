# Whittaker functionals in every residue characteristic

`Langlands.KazhdanPatterson.kpExceptionalWhittakerExistence` proves Corollary II.2.6 of
D. A. Kazhdan and S. J. Patterson, *Metaplectic forms*, Publ. Math. IHÉS 59 (1984), p. 127.
Let \(N\) be `kpFreeDotOrbitImageCount (r + 1) n c` from Theorem I.3.5. Under the hypotheses
of `KPExceptionalWhittakerExistenceStatement`, the space of Whittaker functionals on the
exceptional representation is nonzero if \(N>0\) and one-dimensional if \(N=1\).

The proof applies `kpExceptionalWhittakerExistence_of_completion` from
`KPExceptionalWhittakerExistenceReduction` to `kpExceptionalWhittakerExistenceCompletion`
from `KPExceptionalWhittakerExistenceCompletionProof`. The reduction splits according to
the characteristic of the local field \(F\).

* In positive characteristic the image of \(n\) belongs to the multiplicative group of
  the prime field. Its absolute value is therefore one. The dimension formula
  `kpExceptionalWhittakerDimension` gives both implications.
* In characteristic zero the reduction realizes \(F\) as a finite-place completion
  \(K_v\) of a totally complex number field containing a primitive \(n\)-th root of unity.
  The completion theorem gives both implications at \(K_v\) for either choice of Hilbert
  symbol convention. `kpExceptionalWhittakerExistenceTransport` carries the result along
  the topological field isomorphism \(K_v \simeq F\), including when the residue
  characteristic divides \(n\).
