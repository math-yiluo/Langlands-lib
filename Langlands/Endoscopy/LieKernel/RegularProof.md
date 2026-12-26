# Regular semisimple points and the coherent centralizer scales

The module `Langlands.Endoscopy.LieKernel.RegularProof` proves
[`RegularStatement`](Regular.md), the conjunction of `RegularLocusStatement` and
`NormalizationStatement`, in its full universe `u`.

`RegularProof.regular` is the pair of

* `RegularLocusProof.regularLocus : RegularLocusStatement.{u}`
  (module [`Langlands.Endoscopy.LieKernel.RegularLocusProof`](RegularLocusProof.md)):
  for a connected reductive group $G$ over a nonarchimedean local field $F$ of
  characteristic zero, the regular set of $\mathfrak g(F)$ is open and conull for every
  additive Haar measure, the regular points of the Lie centralizer of a regular $x$ are
  conull in it and share the torus of $x$, and every $y$ near a regular $x$ is regular,
  has the same discriminant factor as $x$, and admits a rational point $g$ whose
  conjugation carries the torus of $x$ onto the torus of $y$ (`SendsTorus G x y g`);
* `RegularNormalization.normalization_of_inputs` applied to `regularLocus`, to
  `ambientExponentialExists : AmbientExponentialExistsStatement.{u}` (module
  [`Langlands.Endoscopy.LieKernel.AmbientExponentialProof`](AmbientExponentialProof.md))
  and to `orbitMeasures : OrbitMeasuresStatement.{u}` (module
  [`Langlands.Endoscopy.LieKernel.OrbitMeasuresProof`](OrbitMeasuresProof.md)); see
  [`RegularNormalization`](RegularNormalization.md) for how the scales $a$ and $b$ are
  obtained, why they are unique, and why $b$ is constant on conjugacy data and locally
  constant on the regular set.

The proof adds no hypotheses: every clause of `RegularStatement` is proved outright.
