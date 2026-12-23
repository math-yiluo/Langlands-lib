# Realization of a prescribed matrix L-group by a quasi-split group

The theorem `quasiSplitRealization` proves `QuasiSplitRealizationStatement`. Let $F$ be a number field and $L$ a closed matrix L-group over its absolute Galois group. Assume a continuous homomorphic section, algebraicity of the dual subgroup, and triviality of every normal subgroup of the dual subgroup consisting of unipotent matrices. The goal is a quasi-split group $H/F$ with a `DualModel` in the given $L$.

## The complex group and its action

Apply `exists_matrixGroup` to the last two assumptions. The closure of the given matrix points in the general linear group gives a smooth complex group $G$ with a closed representation $\rho$. Connectedness of the matrix subgroup implies connectedness of its closure, and the polynomial vanishing condition identifies the rational matrix image with the original subgroup. The rational points of a smooth connected normal unipotent subgroup have trivial image by hypothesis. Closed subgroup containment can be detected on complex points here, giving pseudo-reductivity and hence reductivity over the algebraically closed field.

A matrix normalizing the image acts on $G$ by a scheme automorphism. Indeed, `exists_lift_conj` compares the original closed representation with its conjugate. Their rational matrix images agree and their sources are reduced, so they represent the same subgroup functor.

## Descent and the prescribed representation

Use this lifting property and the section in `exists_pinnedRepresentation_of_section`. The matrix section takes values in the normalizer and factors through a finite Galois group. For the factorization, continuity gives an open subgroup whose image is contained in a sufficiently small ball about the identity, and such a matrix subgroup is trivial. A pinning of $G$ projects the action of the normalizer to automorphisms of the based root datum. Correcting each lift by an element of the dual subgroup realizes the pinned action in the same Galois fibre.

Pinned Galois descent for the dual datum gives the quasi-split group $H$ and a maximal torus choice. Dualizing the comparison gives an equivariant isomorphism from $G$ to the pinned complex dual of $H$. Transporting $\rho$ along it gives a `PinnedRepresentation` with the original matrix image and implementing lifts in $L$.

## The dual model

Apply `PinnedRepresentation.dualModel` with the original hypotheses. The dual torus embeddings come from the intrinsic maps on complex points followed by the transported representation. Closedness allows the polynomial root test to be checked on points over the polynomial ring, independently of the chosen matrix coordinates. Torus character diagonalization supplies the integral weights. Faithfulness and the image equality transfer the centralizer and conjugacy comparisons. Finally, individual inner corrections to the pinned lifts give the required Galois action on each embedded torus. Together these data realize $H$ in the prescribed $L$.
