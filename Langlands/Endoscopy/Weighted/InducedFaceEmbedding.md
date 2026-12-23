# Integral embeddings for the induced rows

This module proves a local compatibility criterion for the ordinary
integrals in the induced rows of Halleck-Dubé, Lemma 16.14, equation
(16.2.2), p. 154. It uses the common integral character lattice of
`InducedDatum`.

For a row and a cut $A$, `InducedBlocks.ClassModel.Embedding` specifies
a cocharacter, an integral embedding of the group at the restricted
node onto its centralizer, and an identification of pinned tori over
the base Levi isomorphism. Pullback on geometric characters has to
agree with the change of coordinates between the two induced data.

The zero set of the direction follows from the embedding. After base
change to the separable closure, `dynamicCentralizerRoots` identifies
the roots of the centralizer with the ambient roots pairing to zero.
Restricting the smaller group's roots along the torus isomorphism
identifies these with the pullbacks of its roots. In the common
lattice the induced root indices of the smaller group range precisely
over the image of $A$. Injectivity of the root and index maps gives
`Embedding.zeros`.

Restricting one geometric representative of the original parameter
into both rows gives two toral points to which `LocalFaceTorus` applies.
This proves geometric conjugacy of the base vectors and identifies the
restrictions of rational Levi characters. `Embedding.toMatch` combines
these results with the rational class transport in `LocalFaceEmbedding`.
For arbitrary coefficients it assumes that rational conjugate Levi
representatives after transport have equal coefficients. For coefficient
one, `KeptModel.matches_of_embedding` supplies the entire comparison
from the embedding alone.
