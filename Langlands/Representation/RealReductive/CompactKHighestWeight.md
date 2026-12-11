# Highest weights for the compact Lie algebra

For a compact Cartan \(\mathfrak t\) and a positive system \(\Delta\), `compactCartanKHighestWeightSpace` takes the common Cartan weight space in a representation of \(\mathfrak k_{\mathbb C}\) and intersects it with the kernels of the positive compact root spaces. The Cartan action is expressed through `complexCartanInKEquiv`.

`compactCartanKHighestWeightSpace_restrict` identifies this space for a restricted representation with `compactCartanHighestWeightSpace` for the original action and the compact positive roots. The complex Cartan action is determined by the real Cartan action, and every compact root space lies in \(\mathfrak k_{\mathbb C}\).

`exists_equiv_of_matching_compactCartanKHighestWeight` identifies two irreducible compact Lie algebra representations by an intertwiner sending one chosen nonzero highest vector to the other when their weights agree. A regular Cartan element selects the positive roots. Reversing the sorted compact root basis orders the eigenvalues increasingly, as required by `exists_intertwiner_of_matching_highest_vectors`. The positive-weight basis vectors kill both highest vectors, and the zero-weight vectors act on them by the same scalars.

This specializes the cyclic highest-weight uniqueness argument to the compact representations used in Knapp, *Representation Theory of Semisimple Groups* (1986), pp. 462–464.
