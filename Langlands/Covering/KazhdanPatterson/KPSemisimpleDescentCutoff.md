# An invariant cutoff for the lifted semisimple descent

`HasCoverSemisimpleDescentCutoff` supplies the descended slice distribution and a clopen neighborhood of zero in its domain. Cutting off on that neighborhood gives a distribution on the fixed algebra invariant under the kernel of the fixed-unit commutator character. It agrees with the slice distribution on tests supported in the neighborhood.

The fixed trace pairing is nondegenerate for a semisimple adjoint action. Its conjugation invariance gives preservation of the specified additive Haar measure, as required by the lifted descent factorization.

At zero in the fixed algebra, the semisimple clopen neighborhood theorem gives an invariant clopen set whose elements can be conjugated into a small ball. The ball lies in the slice domain, so fixed-unit invariance of the domain implies that the clopen set also lies there. Restricting to that set and extending by zero commutes with the fixed-unit action.

This construction makes the descended distribution available on the whole additive fixed algebra for Fourier analysis. It implements the passage from the lifted semisimple slice to its centralizer algebra. [Wen-Wei Li, *La formule des traces pour les revêtements de groupes réductifs connexes II. Analyse harmonique locale*, §§4.2–4.3](https://archive.numdam.org/articles/10.24033/asens.2178/)
