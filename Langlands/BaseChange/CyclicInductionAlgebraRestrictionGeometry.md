# Restriction and regular conjugacy over a finite algebra

Let \(E\) be a commutative \(F\)-algebra with a basis of \(d\) elements over a
field \(F\). Write \(\iota\) for restriction of scalars from
\(\mathrm{GL}_m(E)\) to \(\mathrm{GL}_{md}(F)\) in this basis. For every
\(F\)-algebra automorphism \(\tau\) of \(E\), `algebraRestrictionAut` is the
matrix \(x_\tau\) of the \(F\)-linear map that applies \(\tau\) to each
coordinate of \(E^m\). Then
\[
  \iota(\tau(h))=x_\tau\,\iota(h)\,x_\tau^{-1},
  \qquad
  \det x_\tau=(\det_F \tau)^m .
\]

When \(F\) is a Hausdorff topological field and \(E\) has its module topology,
\(\iota\) is a closed embedding. If \(\iota(\gamma)\) is regular semisimple,
the orbit map from the left coset space \(Z_{\mathrm{GL}_m(E)}(\gamma)
\backslash\mathrm{GL}_m(E)\) to \(\mathrm{GL}_m(E)\), taking the coset of
\(t\) to \(t^{-1}\gamma t\), is also a closed embedding.

These are restriction-of-scalars facts for the normalizer action in
Henniart–Herb, *Automorphic induction for GL(n) (over local nonarchimedean
fields)*, 1995, §4.4, Remark 2 (p. 149), and the regular locus for local
matching in §7.5 (p. 166). The finite-algebra formulation includes the
product of completions used there.

In Lean, the entrywise identity follows by composing the column maps, and
the determinant follows from the determinant of a finite product of
endomorphisms. A linear left inverse to restriction on matrix algebras is
continuous in the module topologies, so restriction is a closed embedding,
which passes to unit groups. Regularity makes the characteristic polynomial
of the restricted matrix separable. The Cayley–Hamilton theorem and
injectivity of restriction show that this polynomial annihilates the
original upper matrix. `isClosedEmbedding_orbitalPoint_of_separable` then
gives the orbit embedding in the upper matrix algebra, and the topology on
the unit group gives the stated orbit embedding there.
