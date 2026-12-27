# The elliptic coefficient for split endoscopic extensions

`Elliptic.regularCoefficient` proves the split
[`RegularCoefficientStatement`](RegularCoefficient.md) by specialization of
[`GaloisTransfer.regularCoefficient`](GaloisTransfer/RegularCoefficientProof.md).
In this setting the endoscopic extension has a continuous homomorphic section.
The coefficient is `Coefficient.kottwitzCoefficient` evaluated on the original
matrix datum with identity Galois projection.

## Constructing global data

For a split triple \(A\), the general result gives centre coordinates \(C\)
for \(A.\mathrm{toGalois}\). The two centre models are already over the
identity projection. To build `GlobalData` we also need a continuous central
cocycle for the parameter \(a\) of \(A\). The datum gives such a cocycle
\(c\) and a central element \(z\) witnessing that \(a\) and \(c\) are
cohomologous.

For any lift \((x,\sigma)\) in the ambient L-group, `C.G.action` shows that
\(xzx^{-1}\) belongs to the dual centre. Rearranging the coboundary relation
inside that centre gives
\[
   a(\sigma)=z^{-1}c(\sigma)\,xzx^{-1}.
\]
Using the continuous section of the datum for the lift proves continuity
and gives central values. For the cocycle law, multiply an arbitrary lift
by the section at a second Galois element. Substituting the formula and
the cocycle law for \(c\) cancels the intermediate factors of \(z\).
This proves `EllipticTriple.isCocycle`. The construction
`EllipticTriple.coefficient` now uses \(C\) and the identity maps for
the untwisted lattice actions.

## Representatives and the formula

The map `EllipticTriple.toGalois` preserves and reflects equivalence by
[`toGalois_equivalent_iff`](GaloisTriple.md). The proof pulls back the
equivalence relation, takes the range of `Quotient.out` on the quotient of
**split** triples, and equips each representative with the data just constructed.

For arbitrary global data with identity projection,
[`ExtensionDatum.comparison_split`](GaloisCoefficient.md) identifies the
two factors and the coefficient with those of the corresponding extension
coordinates. Applying the general result gives their agreement with
`groupTau` for the original group and the endoscopic group, as well as
positivity. The isomorphism `ExtensionDatum.splitOut` identifies the outer
automorphism groups, so the coefficient is
\(\tau(G)\tau(H)^{-1}|\mathrm{Out}(A.D)|^{-1}\) with the split matrix quotient.
