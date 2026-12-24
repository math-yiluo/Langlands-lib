# Continuous χ-data on an admissible set

`CoverDatum.exists_continuous_chi` constructs continuous χ-data as needed for the correspondence of Kaletha, *On L-embeddings and double covers of tori over local fields*, Theorem 3.4.3.

At each symmetric index the group of units fixed by the pair stabilizer contains all units fixed by the Galois group. A Galois element exchanging the index with its negative is nonidentity and fixes these units pointwise. Thus `SignExtension.exists_extension` extends the continuous norm sign from `CoverDatum.exists_pair_sign` to a continuous character of the units of the splitting field. At asymmetric indices we choose the trivial character.

Choose a representative of each Galois orbit of indices and transport its character back to every index in the orbit. Different transporters act identically on units fixed by the stabilizer of the source index. This gives Galois equivariance. Conjugating a transporter of opposite indices by a field automorphism transports the two-conjugate norm predicate, so the quadratic restriction also transports. Each field automorphism is continuous by finite dimensionality.

Finally, for a symmetric index and an exchanging element $s$, the product $x s(x)$ of a field unit and its conjugate is a norm and belongs to the pair units. The character takes value $1$ on this product. Galois equivariance now gives the required inversion under negation. Both characters at an asymmetric pair are trivial.
