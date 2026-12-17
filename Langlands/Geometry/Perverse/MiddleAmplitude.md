# Boundedness and detection by perverse cohomology

Let $X$ have finite type over a finite field or its algebraic closure, with
$\ell$ invertible. The noetherian topology of $X$ is given explicitly to
form the middle t-structure and the functors $H^i_p$ of `TStructureProof`.
`MiddleAmplitudeStatement` supplies the middle cut at zero required by
those constructions and asserts `MiddleAmplitude` for that cut.

Every bounded constructible complex has a lower and an upper middle bound.
For each integer $n$, the upper bound $n$ is equivalent to $H^i_p=0$ on
the complex for every $i>n$. The lower bound $n$ is equivalent to the same
vanishing for every $i<n$. Thus only finitely many degrees can contribute.
A morphism is an isomorphism if and only if it induces isomorphisms on all
these perverse cohomology objects. Every idempotent on a bounded
constructible complex splits.

These are internal consequences of `MiddleTruncationStatement` and
`OrdinaryBoundsStatement`, finite dimension, and the formal properties of a
bounded t-structure. The isomorphism criterion uses the homological functor
of `WeilConjectures.CategoryTheory.Triangulated.TStructure.Homology` on a
cone. Idempotent completeness follows from the bounded t-structure criterion
in `WeilConjectures.CategoryTheory.Triangulated.TStructure.Karoubian`.
