# Exactness of Harish-Chandra translation

`GKModule.translation` tensors a Harish-Chandra module with a second module and takes a prescribed joint generalized central eigenspace. `GKModule.translationMap` restricts the tensor of an intertwiner with the identity to these eigenspaces. Equivariance on pure tensors gives equivariance on the full tensor product, and Lie equivariance gives equivariance for the enveloping centre.

`GKModule.isShortExact_translation` proves the exactness used in Knapp, *Representation Theory of Semisimple Groups* (1986), Theorem 10.50, printed p. 383. Tensoring over the field \(\mathbb C\) preserves the underlying short exact sequence. For a finite-dimensional tensor factor, the tensor products are admissible and their centres act locally finitely in inner type. The natural central projections then preserve surjectivity and identify the translated kernel with the translated image.
