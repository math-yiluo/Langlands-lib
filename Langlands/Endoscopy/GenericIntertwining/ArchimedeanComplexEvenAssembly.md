# Complex even special orthogonal Levi parameters

AGIKMS, *Local intertwining relations and co-tempered A-packets of classical
groups*, §1.7, p. 25 uses the parameter of a tempered Levi representation
for normalization. Section 2.5, p. 44 describes the factors and their
individual parameters. This module constructs the corresponding product
in `ComplexClassical` for complex even special orthogonal groups. It uses
the widened flags of `ArchimedeanEvenLeviFactors` and the GL character
comparison of `ArchimedeanComplexLeviAssembly`.

## Coordinates and embedding

In the group of dimension \(2m+2\), take cuts `c` of rank \(m\) and
use `c.widen` in the ambient torus of rank \(m+1\). The residual group
has dimension \(2(m-c.last)+2\), which can be two. `EvenDualLevi c` is
the product of the general linear groups indexed by `c.widen.ends` and
this residual special orthogonal group over \(\mathbb C\).
`widenedEvenLeviEmbedding` uses the block equivalence `evenLeviBlockEquiv`
and the subgroup inclusion. `evenLeviWeil` pairs the diagonal general
linear homomorphisms with the residual homomorphism. Its projections
are given by `evenLeviWeil_block` and `evenLeviWeil_residual`.

The torus rank equality
\[
  m-c.last+1=m+1-c.widen.last
\]
identifies the residual coordinates with the middle coordinates of the
widened flag. `middleCharacter` reindexes by this equality. The proof
of `resEquiv_evenParameter` reduces reindexing a diagonal matrix to
reindexing the torus character by induction on the equality.
`evenLeviWeil_diagonal` then uses the matrix formula underlying
`leviParameter_bcParameter` for the symplectic index set. The diagonal
matrices and block embedding in these coordinates also give the
special orthogonal formula. In `evenLeviWeil_conjugate` a residual
conjugating element extends by the identity on the GL blocks. This
gives conjugacy inside the ambient special orthogonal group.

## Tempered representations

`IsEvenLeviParameter c π φ` records a Hilbert block model for \(\pi\),
irreducible unitary tempered factors, `IsGLCharacterParameter` for
each GL factor, `IsEvenParameter` for the residual representation,
and equality of \(\varphi\) with the assembled homomorphism.
`IsEvenLeviParameter.continuous` and `.bounded` combine the projection
results. `BoundedEvenLevi` bounds entries of the chosen diagonal GL
representatives by one and requires `IsBoundedParameter` on the
residual projection. For `.ambient`, the conjugacy formula reduces
continuity and boundedness to the diagonal parameter with the assembled
unitary torus characters.

`exists_isEvenLeviParameter` takes an irreducible unitary tempered
Hilbert representation of the widened Levi with a Haar measure on its
zero group. Applied with `TemperedGLParameterStatement`, the theorem
`specialComplex_exists_temperedBlocks` supplies the factors and GL
parameter data. The proof extracts each GL character family and applies
`exists_isEvenParameter` with `EvenTemperedPresentationStatement` at
index \(m-c.last\) and a Haar measure on the residual zero group.
These two classification inputs are hypotheses. The result gives a
continuous bounded labelled parameter. Flags exhausting the middle
coordinates and passage to full orthogonal groups are outside this
construction.
