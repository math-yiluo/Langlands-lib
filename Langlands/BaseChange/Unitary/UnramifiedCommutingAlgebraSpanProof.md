# Spanning the commuting algebra

Let \(A\) be a family of endomorphisms of the principal series for a unitary unramified
character \(\chi\). Assume that \(A(w)\) is normalized for every \(w\in W_\chi\).
For each such \(w\), `unramifiedUniformSelfIntertwinerExistence` gives a uniformly
normalized operator. Along the deformation and flat sections used for \(A(w)\),
uniqueness of the limit identifies the two operators on the compact subgroup.
The Borel Iwasawa decomposition and covariance of induction give equality on the entire
group. Thus `isUniformlyNormalized_of_isNormalized` gives uniform normalization for
every member indexed by the stabilizer.

The reduction `unramifiedUnitaryCommutingAlgebraSpan_of_uniform` applies the uniform
spanning theorem to this same family. Its image on \(W_\chi\) spans the whole commuting
algebra over \(\mathbb C\). The argument places no condition on values outside \(W_\chi\).

This is the spanning theorem of Harish-Chandra as stated in Keys, *Reducibility of
unramified unitary principal series and class-1 representations*, §2, printed p. 398.
For the spherical normalization see Casselman, *The unramified principal series of
p-adic groups I. The spherical function*, Theorem 3.1, printed p. 397.
