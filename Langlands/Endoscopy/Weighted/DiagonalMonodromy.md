# Elliptic monodromy from prescribed coordinates

Fix a Levi quotient chart \(C\), an auxiliary value \(a\) over the finite
field \(K\) with its regular elliptic lift, and a system \(T\) of
homogeneous polynomial generators for the invariant algebra over \(k\).
`AuxiliaryValue.coordinates` is the vector of the values of these
generators at \(a\).

The polynomial presentation recovers \(a\) from this vector.
`aeval_coordinates` and `aeval_action` express evaluation of polynomials
and of their translates under a root datum action. In particular, for
finite root index set, every translate of the Levi root discriminant
evaluates to a nonzero scalar by its invariance and `AuxiliaryValue.discriminant`.

Let \(A\) be either descended chart ring of a diagonal pencil of positive
exponent over \(k\) with splitting field \(K\). Let \(F\) be its fraction
field and \(\Omega/F\) a separably closed Galois extension. Assume the
Levi root index set is finite and the ambient Weyl group order is a unit
in \(k\). Suppose functions \(x_i\in A\) have the prescribed coordinates
as their values at a free split point \(o\).

`monodromy_of_coordinates` gives a toral lift over \(\Omega\) of the
generic invariant point defined by the \(x_i\). It also gives one
\(\sigma\in\operatorname{Gal}(\Omega/F)\) acting by an elliptic Weyl
twist on every such lift.

Indeed the \(x_i\) give a homomorphism from the invariant algebra to
\(A\) by polynomial evaluation. Its reduction is \(a\), as can be checked
on the generators. The same check after mapping to \(\Omega\) identifies
the generic point. Now `DiagonalPlace` supplies integral closedness and
`Free.residue_surjective` gives surjectivity at \(o\), so
`AuxiliaryValue.monodromy` applies.
