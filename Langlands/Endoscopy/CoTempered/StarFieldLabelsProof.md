# Reading Weil labels after exchange

`starFieldLabels` proves `StarFieldLabelsStatement`. It uses the two special linear factors to read the same Weil names on the tempered side of the computation in AGIKMS, §7.3, pp. 126–129, and on the ordinary segments.

First `starCatalog`, applied to the packet coordinates and to the common block models, whose ground compatibility is `StarFieldModels.compatible`, gives recognition by block traces and linear independence at every key.

At each key, the common field comparison `StarFieldModels.move`, a topological isomorphism onto the Weil group of the fixed field, and its agreement with the identification of the ground Weil group give the required Weil coordinates.

For a tempered parameter, exchange the two special linear factors on a representative. The resulting class still fits the group and is co-tempered. Since the exchange is involutive on classes (`swapClass_swapClass`), `swapLabels` identifies the image of the block multiset under the permutation with the block multiset of the exchanged parameter. Thus the image of each good occurrence lies in this multiset, even when a block occurs several times.

The first factor of each such image is trivial on the Deligne group (`StarFieldModels.first_trivial` at the co-tempered exchanged key), so its value at any special linear argument equals its value on the Weil norm graph. Its Weil representation is irreducible (`StarFieldModels.simple_weil`), and `StarFieldModels.block` assembles the first factor, the block representation and their tensor formula into a `WeilArthurBlock`. Consequently the first branch of `temperedLabels` applies. The singleton formula for `WeilArthurBlock` and the inverse of the chosen embedding identify the label, and its length is the positive Arthur dimension of the exchanged block. To recover the trace, exchange the two arguments (`ExchangesAt.trace`), pass to the common field (`StarFieldModels.at_key`) and identify the given Weil coordinate with the common one by their images in the ground group. Sum the diagonal entries of the tensor formula over the two matrix indices. This gives the product of the Weil trace and the special linear trace at the exchanged Arthur length.

Finally take the inverse image, under the bijection given by the surjective embedding, of the irreducible Weil class of each ordinary factor. Continuity and simplicity give the singleton formula on all these factors. For the marked one, compare the two singleton multisets for the same GL representation and use injectivity of the embedding.
