# Transport of tori in the archimedean product

For Langlands–Shelstad (1987), §§1.3, 3.2 and 3.4, the proof compares
$\Delta_I\Delta_{III_1}$ using the homomorphism furnished by sign duality.
Write $z$ and $y$ for the old splitting and conjugacy classes, $y'$ for
the new conjugacy class and $f$ for transport on cohomology of the simply
connected tori. `isSplittingInvariant_transport` supplies the new splitting
class $f(z)f(y)^{-1}y'$. With the new fixed dual point, the sign pairing
is a character $\chi$ by `exists_hom_hasSignValue_iff`. Thus the product
of the two new terms is

$$
  \chi(f(z)f(y)^{-1}y')\chi(y')^{-1}=\chi(f(z))\chi(f(y))^{-1}.
$$

The lemma [`hasSignValue_torusH1Map`](ArchDualityProof.md) transports both
original sign values along the isomorphism, identifying this expression
with the old product. `deltaZeroAlongTransportReduction` transports the
remaining witnesses, including the cocycle for $\Delta_{III_2}$, and
compares the root products before applying the `placePower` exponent.

The geometric argument proves the endoscopic centralizer bound and root
correspondence needed to obtain the transport. It compares the induced
actions on the lattice of the common dual torus, using separation by
complex points and compatibility of coroots. The final reduction uses
this root correspondence in constructing isomorphisms of the ambient,
simply connected and endoscopic tori. These arguments adapt
`DeltaIDeltaIIIOneTransportProof`, `AlongTransportProof` and the Weil
torus comparisons to the archimedean choices.
