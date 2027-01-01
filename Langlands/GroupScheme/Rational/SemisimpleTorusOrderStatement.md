# Torus order and simple roots of multiplicity one

Let \(G\) be semisimple over a field of \(q\) elements. Let \(S\) be a maximal
split torus and suppose a maximal torus \(T\) represents its centralizer.
Choose a generic cocharacter of \(S\), and let \(m\) count the simple relative
roots whose adjoint weight space has dimension one.

`Langlands.GroupScheme.SemisimpleTorusOrderStatement` asserts that some
permutation \(\sigma\) of \(r=\dim\operatorname{Lie}(T)\) letters has exactly
\(m\) fixed points and satisfies
\[
  \#T(k)=|\det(qI-P_\sigma)|,
\]
where \(P_\sigma\) is its integer permutation matrix.

This is an internal formulation for comparing the torus factor with the
first-order Bruhat expansion. Its motivation is that the absolute simple
roots span a full-rank sublattice of the character lattice in the semisimple
case. On these roots Frobenius acts by a permutation, and a singleton orbit
corresponds to a one-dimensional relative weight space. The formulation
retains just the fixed-point count and determinant needed for the comparison.
