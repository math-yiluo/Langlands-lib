# Clopen semisimple slices for Lie algebra conjugation

Let \(F\) be a complete, perfect, nontrivially normed ultrametric field and
let \(A\) be a finite-dimensional normed \(F\)-algebra which is semisimple
as a ring. The Lean field and algebra universes are independent. For an
element \(X_0\) outside all central translates of the nilpotent cone, the
semisimple polynomial selector gives a noncentral element \(S\) whose
left multiplication endomorphism is semisimple. The centralizer algebra
\(B=C_A(S)\) is semisimple and has smaller dimension than \(A\). The selector
is defined on a clopen coefficient neighbourhood and commutes with
conjugation. The points whose selected roots are conjugate to \(S\) form
a clopen set containing \(X_0\) since the orbit of \(S\) is relatively
clopen in the root set of the separable polynomial.

In \(B\), take the points whose selected root is \(S\). This is a clopen
slice invariant under \(B^\times\), since the conjugacy orbit of the central
element \(S\) in \(B\) is a singleton. Every point with selected root
conjugate to \(S\) can be conjugated into this slice. The selected root is a
polynomial in the point, so a point with selected root \(S\) commutes
with \(S\). This identifies the ambient clopen set with the saturation
of the slice. Equivariance also shows that any ambient unit carrying
one slice point to another centralizes \(S\).

`exists_lieSemisimpleSliceNeighborhood_mem` places the given point
in the slice itself. The selected root \(S\) is a polynomial in
that point, so they commute and the point belongs to \(B\). The root
condition defining the slice then holds by the choice of \(S\).

At a slice point \(X\), a vector commuting with \(X\) commutes with its
selected root and belongs to \(B\). The restriction of the commutator
with \(X\) to the complementary subspace \(\operatorname{im}(\operatorname{ad} S)\)
is therefore injective and hence surjective. Together with the direct
sum decomposition this gives the span condition for the openness of
conjugation from the units times the slice.

The result is the clopen neighbourhood and transporter geometry used
in Harish-Chandra, *Admissible invariant distributions on reductive
p-adic groups* (AMS, 1999), §2, Corollary 2.3, printed pp. 14–15, and §3.3,
printed pp. 23–25. The construction uses characteristic coefficients in
companion coordinates for the algebra \(A\).
