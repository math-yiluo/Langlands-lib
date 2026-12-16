# Discrete traces with the changed local embeddings

This is the spectral counterpart of `KPTraceCorrectedWords` in the
comparison of Flicker and Kazhdan (1986), §§19–20. It derives the
analogue of `tameWordTrace` for the coordinates specified by
`CorrectedPlaces`.

At a single tame place, `exists_changedTraceModel` starts with the
admissible irreducible local model of `exists_tameTraceModel` and
precomposes its action with a power-preserving topological group
automorphism $e$. Admissibility and irreducibility are invariant under
this transport. The intertwining maps for the old model still intertwine
when the adelic embedding is also precomposed with $e$, so their ranges
still span densely. Since $e$ fixes the coefficient subgroup, the new
model is genuine for the same character. Applying
`kpTameSphericalFixedLine` to this model gives dimension one for the
invariants under the split integral subgroup whenever they are nonzero.

`CorrectedPlaces.embedding` is the resulting family of adelic embeddings.
`embedding_eq` identifies each with the local embedding after the
coordinate used for insertion. Composition gives continuity of the local
orbits. `parameter` reads the spherical parameter of a subspace with
these embeddings and the original local standard tests.

`wordTrace` assumes a finite right-invariant quotient measure, an
orthogonal decomposition of the discrete part into irreducibles and a
trace-class operator whose range is discrete, genuine and fixed under
all the modified outside levels. It proves two conclusions.

* On the support of the compression weights, each standard Hecke
  eigenvalue is bounded in absolute value by the integral of the absolute
  value of its local test.
* For each ordered word, the weighted sum of the products of the
  corresponding eigenvalues (with adjoints as prescribed by the word)
  converges to the trace of the word composed with the operator.

The proof applies `kpDiscreteWordTrace`, using the changed local models,
the zeroth and last standard test identities and inversion invariance of
the local Haar measures from triviality of the cover modular character.
