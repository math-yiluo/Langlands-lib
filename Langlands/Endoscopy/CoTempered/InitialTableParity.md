# Length parity and tempered support

`InitialTableParityStatement` is a derived form of the good-parity condition used in [AGIKMS, Lemma 7.2.2, pp. 122–124](https://arxiv.org/abs/2410.13504v3). Its purpose is to use that condition throughout the recursion of the initial case in §7.3, including the smaller tempered occurrences that arise after removing pairs.

Fix common field models of the packet table, packet coordinates, presentations at all keys and a permutation exchanging the two special linear factors at every key. Name the irreducible Weil classes injectively in a type $W$, and choose any default element of $W$ for the label construction `temperedLabels`. For every tempered good occurrence, two entries with the same Weil label have lengths congruent modulo two. In particular the presence of length one forces all lengths on that line to be odd.

For the other conclusions assume also that the catalog realizes a swap for each block of Arthur length one, and that `StarCuspidalTrace` is given for the duality, standard modules and GL segments. If a second tempered packet label represents the same table representation as a tempered good occurrence, its parameter has empty bad part. This conclusion does not require an identification of the two keys.

Finally let $U$ be a permutation whose inverse acts by the given duality. Suppose the dual of every tempered good occurrence admits standard data with the same group sign on the residual representation, and every tempered representation in the table has a tempered packet label. Then the duals admit standard data whose residual representations have tempered good labels, as required by `InitialLanglands.Supported`.
