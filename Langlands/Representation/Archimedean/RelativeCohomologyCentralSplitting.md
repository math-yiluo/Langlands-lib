# Central characters in relative cohomology with tensor coefficients

Let \(P=(K,\mathfrak l)\) be a complex Harish-Chandra pair. Write \(H^q_P(Y)\)
for the relative cohomology with coefficients in a vector space \(Y\) carrying
the group and Lie algebra actions used by `P.cohomology`.

## Lifting through an injective coefficient map

Let \(f:X\to Y\) be an injective coefficient intertwiner. If every relative
cochain with coefficients in \(Y\) takes values in the image of \(f\), then
`cohomologyMap_bijective_of_forall_mem_range` gives a bijection
\(H^q_P(X)\to H^q_P(Y)\) in every degree.

The inverse of \(f\) on its image defines `liftAlternating`. Injectivity lets
the lifted cochain inherit both the relative condition and \(K\)-equivariance.
Postcomposition with \(f\) commutes with the Chevalley–Eilenberg differential,
so a lift of a cocycle is a cocycle. In positive degrees a lift of a cochain
whose differential is the image of a given cocycle shows that cocycle is a
coboundary. In degree zero the coboundary submodule is zero and injectivity
applies directly.

## Restricting the first tensor factor

Let \(z:Z\to K\) act trivially on \(\mathfrak l\) under the adjoint action.
Suppose \(Z\) acts on \(E\) through \(\chi^{-1}\), and an injective
coefficient intertwiner \(g:X\to V\) has image containing the whole
\(\chi\)-space of \(V\). Then `cohomologyMap_tensorRight_bijective` gives a
bijection
\[
H^q_P(X\otimes E)\longrightarrow H^q_P(V\otimes E)
\]
induced by \(g\otimes 1\).

Equivariance and the trivial adjoint action imply that each cochain value in
\(V\otimes E\) is fixed by \(Z\). In the finitely supported coordinates given
by any basis of \(E\), each coordinate of such a value transforms through
\(\chi\). Lifting each coordinate along \(g\) puts the value in the image of
\(g\otimes1\). Tensoring over \(\mathbb C\) preserves the injectivity of \(g\),
so the lifting criterion applies.

## Splitting the second tensor factor

For a representation of a commutative group, `iSupIndep_characterVectors`
deduces independence of the character spaces from Mathlib's
`Module.End.independent_iInf_maxGenEigenspace_of_forall_mapsTo`. A vector
on which the group acts through a character lies in the simultaneous
generalized eigenspace indexed by its scalar values. Distinct unit-valued
characters give distinct scalar functions.

Suppose \(z(Z)\) acts on a finite-dimensional coefficient space \(E\) by
operators commuting with its group and Lie algebra actions. Given an internal
direct sum \(E=\bigoplus_i E_{c_i}\) of character spaces,
`tensorCharacterSum_bijective` shows that the inclusions induce a bijection
\[
\bigoplus_i H^q_P(V\otimes E_{c_i})\longrightarrow H^q_P(V\otimes E).
\]
The inverse of the direct-sum inclusion on \(E\) defines `internalProjection`.
Each projection commutes with the two coefficient actions, giving the
intertwiner `tensorCharacterProjection` after tensoring on the left by \(V\).
There are finitely many nonzero summands of \(E\), and the sum of the induced
cohomology projections is the inverse to the displayed map. The two
composition identities follow from the corresponding identities of inclusions
and projections on \(E\) and linearity and functoriality of `cohomologyMap`.

These are algebraic consequences of the relative complex in
`HarishChandraPair`, the coefficient maps in `RelativeCohomologyMaps` and
`RelativeCohomologyTensorCoefficients`, and the character-space constructions
in `RelativeCohomologyCharacter`.
