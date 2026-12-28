# The invariant split torus in a descended grading

`geometricInvariantTorus` proves `GeometricInvariantTorusStatement` of
`FacetGeometricSplit`. Suppose that $k$ is finite, the geometric grading
$\Gamma$ is standard, and the residual grading $L$ descends from $\Gamma$.
The proof produces a split subtorus of $L.C^\circ$ of rank equal to the
rank of the invariant integral directions, together with both weight tests
for every cocharacter. The upper bound on the split rank is a separate
hypothesis in `geometricSplit_of_pieces`.

## Construction over the algebraic closure

Use `InvariantTorus.exists_quotient` from `FacetInvariantLattice` to obtain
a split $k$-torus $S$ of the prescribed rank and a surjection $q$ from
the datum's characters to $X^*(S)$ constant on every tame orbit. The lemma
`realize` gives a closed embedding $a$ of $S_{\bar k}$ in the pinned torus
that induces $q$ after identifying characters. Write $b$ for the composite
with the pinned torus inclusion. By `actions` in `FacetInvariantPoints`,
inertia fixes its image on points and twisted Frobenius carries the image
of $z$ to the image of $\operatorname{Frob}(z)$. The lemmas `fixed` and
`factor` give a factorization $c$ of $b$ through $\Gamma.j$.

## Descent and connectedness

Write $\psi$ and $\psi_C$ for the isomorphisms supplied by descent on the
ambient and fixed groups. In `descend` the map $f=\psi_C^{-1}\circ c$
satisfies
\[
  \psi\circ L.j_{\bar k}\circ f=b.
\]
Since $b$ and $\psi\circ L.j_{\bar k}$ are closed embeddings, $f$ is also
a closed embedding. The lemma `transfer` computes this equality on points
using naturality of the base change equivalence. Compose both sides of the
proposed Frobenius equivariance of $f$ with $L.j$ and transport by $\psi$.
Naturality of Frobenius for $L.j$ and the twisted Frobenius clause of
descent turn the resulting equality into the point identity for $b$ above.
Both maps on points used for the comparison are injective.

The lemma `splitTorusHom_descent` in `FacetTorusFrobeniusDescent` now gives
a closed embedding $g:S\to L.C$ with geometric extension $f$. Connectedness
of $S$ factors $g$ through $L.C^\circ$. This factor $s$ is again a closed
embedding since the identity component inclusion is closed. Its composite
into the ambient residual group still gives $b$ after base change and
transport by $\psi$.

## Cocharacters and grades

For a cocharacter $\nu$ of $S$, `direction` pairs the geometric cocharacter
$a\circ\nu_{\bar k}$ with the chart characters. This defines an integral
linear functional $\ell$ on the original lattice. Associativity expresses
these pairings using the pullbacks by $a$, hence invariance of $q$ gives
invariance of $\ell$. Compatibility of the base change of a cocharacter
with composition identifies its ambient image under $\psi$ with the
cocharacter used in the pairing. Finally, `InvariantWeights.comparison`
in `FacetInvariantWeights` applies the Lie algebra clause of descent to
identify the weight-two and weight-at-least-three conditions with
`t.weightTwo` and membership in `t.higher` on every grade.
