# Lifting coordinates through a bracket pairing

`gradedBracketPartners` treats each positive integral eigenvalue \(k\)
of \(\operatorname{ad}D\) separately. Write \(E\) and \(F\) for the
eigenspaces of weights \(k\) and \(1-k\). The map
\[
 B:E\to F^*,\qquad B(X)(Y)=f([X,Y])
\]
is injective by the left kernel hypothesis. Its dual is therefore
surjective. Lift each coordinate of a basis of \(E\) to a member of
\(F^{**}\) and use `Module.evalEquiv` to realize that lift by a vector
of \(F\). Evaluating on basis vectors gives the identity matrix.

The positive integers that occur as eigenvalues form a finite set,
by pulling back the finite real spectrum along the injective cast.
Use the disjoint union of the finite basis index sets and transport it
to a finite ordinal. `Tuple.sort` then orders this family by degree,
moving each partner along with its basis vector. For the spanning
assertion, a nonzero homogeneous vector determines a member of the
finite spectrum. Its basis expansion in that summand uses only vectors
in the required degree, which are located using the inverse of the
sorting equivalence. The zero vector belongs to every span.
