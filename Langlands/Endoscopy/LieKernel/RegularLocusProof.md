# The regular locus of the Lie algebra

The module `Langlands.Endoscopy.LieKernel.RegularLocusProof` assembles
[`RegularLocusStatement`](Regular.md) from its clauses. Let $F$ be a nonarchimedean local
field of characteristic zero and $G$ a connected reductive group over $F$, with Lie
algebra $\mathfrak g(F)$ (`Space G`) carrying its module topology and Borel σ-algebra.

`regularLocus_of_ae h` proves `RegularLocusStatement.{u}` from the hypothesis `h` that,
for every such $F$ and $G$ and every additive Haar measure $dX$ on $\mathfrak g(F)$,
almost every point is regular. The other clauses are proved outright in the Library
modules:

* openness of the regular set: `RegularLocal.isOpen_regular`
  (module `Langlands.Endoscopy.LieKernel.RegularLocal`);
* for regular $x$ and every additive Haar measure $dV$ on its Lie centralizer
  `Cartan G x`, almost every $v$ is regular with `torus G v = torus G x`:
  `RegularCartan.cartan_ae` (module `Langlands.Endoscopy.LieKernel.RegularCartanConull`);
* for regular $x$, every $y$ near $x$ is regular, has the same discriminant factor as $x$,
  and admits $g \in G(F)$ carrying the rational torus of $x$ onto that of $y$ by
  conjugation: `RegularLocal.eventually_regular`. The element $y$ itself need not be
  conjugate to $x$ (for $G = \mathbb G_m$ the adjoint action is trivial while every point
  is regular); the proof writes $y = \operatorname{Ad}(g)v$ for a regular $v$ in
  `Cartan G x` near $x$, whose torus is that of $x$.

`regularLocus` proves `RegularLocusStatement.{u}` by supplying `h` with
`RegularGeneric.ae_regular` (module `Langlands.Endoscopy.LieKernel.RegularAe`): for every
additive Haar measure $dX$ on $\mathfrak g(F)$, almost every $x$ is regular.
