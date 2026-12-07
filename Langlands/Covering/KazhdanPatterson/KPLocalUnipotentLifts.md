# Local unipotent lifts in the Kazhdan–Patterson cover

Kazhdan and Patterson use the lifted upper unipotent group \(N_v^*\) in the local
transformation law for the sections and the normalized integral level in the local
spherical condition. See *Metaplectic forms*, §II.1, p. 109. The underlying group
in this module is the local cocycle extension in a restricted product datum `D`
over a number field. The degree \(n\) is nonzero and the central coefficient group
has exponent dividing \(n\). The module derives the compatibility of the local
and adelic unipotent lifts from the canonical splitting
`glUpperUnipotentSplitting` and the properties of that datum.

## Local and adelic coordinates

The maps `kpAdeleEval` and `kpAdeleSingle` evaluate an adele at one place and
insert a local element as an adele supported at one place, respectively. Their
composite is the identity at the chosen place and zero elsewhere.
`kpAdelicGLEval` evaluates an adelic invertible matrix at a place. Its values
determine the matrix, and on the image of a local cover factor they give the
local projection at that place and the identity at the other places.

The homomorphism `kpLocalUpperUnipotentLift` is
`glUpperUnipotentSplitting` for the local cocycle projection. Its composite
with that projection is the inclusion of the upper unipotent group.
`kpLocalLiftedUnipotent` is the image of this homomorphism.

## Compatibility, generation, and integral normalization

An upper block unipotent matrix with parameter \(C\) is the \(n\)-th power of
the block unipotent matrix with parameter \(C/n\). The local lift of \(C/n\),
embedded in the adelic cover, and the adelic block lift of the corresponding
single-place parameter have equal projections at every place. The projection
has central kernel of exponent dividing \(n\), so their \(n\)-th powers agree.
This proves `localEmbedding_kpLocalUpperUnipotentLift_blockUnipotent`. Conversely,
if a local element embeds as an adelic block lift, evaluating the upper-right
block at all places shows that its parameter is supported at that local place.
Compatibility and injectivity of `D.localEmbedding` then put the element in
`kpLocalLiftedUnipotent`.

The proof of `kpLocalLiftedUnipotent_le_of_blockUnipotent` uses generation by
elementary upper root matrices. Each root matrix is a block unipotent matrix
across the cut after its row. The same generation argument applies when the
upper off-diagonal entries lie in an additive subgroup of the local field.
Conjugation by a diagonal matrix rescales the upper off-diagonal entries and
preserves the diagonal ones. The canonical splitting respects this conjugation
by `conj_glUpperUnipotentSplitting`.

At a tame place \(n^{-1}\) is integral. For an integral block parameter \(C\),
the normalized integral lift of the block with parameter \(C/n\) has the same
projection as the canonical unipotent lift of that block. Taking \(n\)-th
powers again gives equality, so the canonical lift of \(C\) lies in the
lifted level. Generation by the integral root matrices gives
`kpLocalUpperUnipotentLift_mem_liftedLevel` for every integral upper unipotent
matrix.

## Reference

D. A. Kazhdan and S. J. Patterson, *Metaplectic forms*, Publications
Mathématiques de l'IHÉS **59** (1984), §II.1, printed p. 109 (PDF p. 76).
