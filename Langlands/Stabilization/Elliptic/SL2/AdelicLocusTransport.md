# Transporters for points of the adelic locus of a regular elliptic class of SL₂

Let $F$ be a number field, $E$ a quadratic extension with presentation
$p(E)$ by a nonsquare $d$, and $z$ a regular point of the norm-one torus
$T_d(F)$. Write $\gamma = \mathrm{embed}(z)\in\mathrm{SL}_2(F)$, viewed in
$\mathrm{SL}_2(\mathbb A)$ through the diagonal embedding.

`exists_transports_of_mem_adelicLocus` proves the following. Let $x$ be an
adelic point of $\mathrm{SL}_2$ in the adelic locus of the geometric class
`I.cl (I.tr ⟨E, z⟩)`. Then some $g\in\mathrm{GL}_2(\mathbb A)$ satisfies
$g\gamma g^{-1} = x$ (`Transports`). This is the existence of transporters in
the definition of `OrbitalData.Transported` in
[`Measures`](Measures.md).

## Proof

* By `TraceIndex.cl_spec` the geometric class is `geometric z`. This is the
  class of $\gamma$ over the algebraic closure $\bar F$.
* Membership in `adelicLocus` says that the images of $x$ and of $\gamma$ in
  the points over $\mathbb A\otimes_F\bar F$ are conjugate. The images are
  taken along `includeLeft` and `includeRight`.
* Matrix coordinates are a group isomorphism. They are natural in the test
  algebra (`coordinates_affinePointMap`). So the two matrices
  $\iota(\gamma)$ and $\iota(x)$ are conjugate in
  $\mathrm{SL}_2(\mathbb A\otimes_F\bar F)$, where $\iota$ is induced by
  $\mathbb A\to\mathbb A\otimes_F\bar F$. Both routes from $F$ to
  $\mathbb A\otimes_F\bar F$ are the structure map.
* `adelicTrace` proves `AdelicTraceStatement`. Its first clause turns this
  conjugacy into equality of traces. Its second clause turns equal traces
  into a transporter in $\mathrm{GL}_2(\mathbb A)$. The nonsquare hypothesis
  is `(p E).nonsquare`.

`coordinates_affinePointMap` is the naturality statement also proved as
`coordinates_map` in `Langlands.Stabilization.Elliptic.SL2.DeterminantProof`.
This module does not import that file. `map_map_specialLinear` composes two
coefficient maps of $\mathrm{SL}_2$.

## Sources

The transporters are those in the measure normalization of
[`Measures`](Measures.md), whose page lists its sources. The Lean proof derives
their existence from `adelicTrace` as above.
