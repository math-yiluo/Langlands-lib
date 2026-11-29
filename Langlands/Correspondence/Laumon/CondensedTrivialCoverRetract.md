# Constant functions in a finite character covering

Let \(\Lambda\) be a commutative condensed ring and \(Y\) a scheme over
a scheme \(X\). The lax monoidal unit of direct image,
`condensedCoverUnit`, is the canonical map sending constants to
coefficient functions on the source \(Y\): it maps the regular
\(\Lambda\)-module on \(X\) to the direct image of the regular module
on \(Y\). Pullback along any map \(Y\to Y\) over \(X\) preserves this
map (`condensedCoverUnit_invariant`), by monoidal compatibility of the
direct-image comparisons. The adjoint of the canonical map identifies
the pullback of the regular module with the regular module on \(Y\).

For the splitting `condensedCoverUnitRetract`, assume that \(Y\to X\)
is finite étale and surjective, that a finite commutative additive
group \(G\) acts on \(Y\) by automorphisms over \(X\) so that two
points of \(Y\) with values in an algebraically closed field and the
same image in \(X\) differ by the action, and that the order of \(G\)
is a unit in the global sections of \(\Lambda\). The canonical map is
then an eigenmap for the trivial character, and the recognition
theorem `isIso_condensedEigenmap_factor` identifies it with the image
of the trivial-character projector. This gives a retraction of the
canonical map. The unit hypothesis on the order of \(G\) is part of
the statement.

Separately, let \(\sigma_a\colon Y\to Y\) be maps over \(X\) indexed by
a finite commutative additive group \(G\), and let \(\chi\) be an
additive character of \(G\) with \(\sum_a\chi(-a)=0\). The weighted
averaging endomorphism for \(\chi\) annihilates the canonical map from
the constants: each term acts on it by its scalar weight, and those
weights sum to zero. By monicity of the image inclusion the composite
of the canonical map with the image factor of the averaging
endomorphism is zero; this is
`condensedCoverUnit_comp_factorThruImage_eq_zero`. This statement
needs only the zero-sum hypothesis.

For the finite Kummer layer of Laumon 1987, Remarque (1.1.3.7),
p. 140, the character takes values in the characteristic-zero field
\(\overline{\mathbf Q}_\ell\). There the order of the covering is
invertible, and the sum of a nontrivial character is zero: reindexing
the sum by an element on which the character is nontrivial multiplies
it by that character value, and the character value minus one is
invertible. These identities pass to the global sections of the
coefficient ring through the ring map from the scalars. The two
statements then separate the trivial and nontrivial summands of the
Kummer covering.
