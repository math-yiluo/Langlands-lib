# Integration over the finite adelic cover

Fix a nonempty finite set of selected places with tame complement and local splitting data at the selected places. `KPTraceCoverData.jointCoverMass` compares product Haar measure in `jointCoverCoordinates` with Haar measure restricted to the open image in the finite cover. The outside compact product has Haar probability `kpJointTailLaw`. Using the scale of the proper surjection onto the image accounts for the kernel of the product map. `jointCoverMass_pos` follows from `kpJointOpenProduct.scale_pos`.

`jointCoverProduct_finite` takes selected ordinary and covering Schwartz–Bruhat tests whose extensions by the prescribed outside units satisfy `kpJointFiniteData`. For a finite invariant quotient measure, compose the selected integrated covering tests with the compression of an operator $B$ commuting with finite translations to the genuine discrete outside level. On any vector $x$ the result is

$$
 c\int k(y)R(y)P B P x\,d\eta(y),
$$

where $c$ is `jointCoverMass`, $k$ is `finiteCoverTensor` of the extended covering tests with inverse genuine character, and $P$ projects to `jointCoverBase`.

The proof uses `kpJointFiniteSchwartz_of_selected` and `kpJointFiniteUnits.tensors` for continuity, and `kpJointTensorPullback.cover` for support on the open range and the product formula there. `jointCoverCompression` separates the outside projection. `kpJointOpenProduct.test_product` then performs the compact average and the remaining local integrals in those coordinates, using `jointCoverMap_single` to recover the local embeddings.
