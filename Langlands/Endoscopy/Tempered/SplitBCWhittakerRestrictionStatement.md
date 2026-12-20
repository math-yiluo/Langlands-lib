# Restriction of the pinned datum in split types B and C

`SplitBCWhittakerRestrictionStatement` uses the embedding of the standard
Levi given by `SplitBC.LeviBlocks.leviEquiv` over a p-adic field. Let
\(G\) be the split symplectic or odd special orthogonal group of rank
\(n\), \(c\) the cuts, \(d_i\) their successive widths, and \(G_0\) the
group of the same family of rank \(n-c.\mathrm{last}\).
For any additive character \(\psi\), the assertion is `IsBlockDatum`
for the ambient and residual pinned characters. This means both of the
following.

* The preimage of the ambient maximal upper unipotent subgroup is exactly
  \(\prod_i U_{d_i}\times U_0\), with \(U_{d_i}\) the upper unitriangular
  subgroup of \(\mathrm{GL}_{d_i}\) and \(U_0\) the corresponding
  maximal unipotent subgroup of \(G_0\).
* On this preimage the ambient character is
  \[
    (a,h)\longmapsto
    \left(\prod_i \mathtt{entrywiseCharacter}(\psi,d_i)(a_i)\right)
    \mathtt{whittaker}(G_0,\psi)(h).
  \]

This entry calculation expresses the datum inherited by the Levi in
Atobe, Gan, Ichino, Kaletha, Mínguez and Shin, *Local intertwining relations
and co-tempered A-packets of classical groups*, arXiv:2410.13504v3,
§1.8 p. 27, used for the generic action in §D.2 pp. 181–182.
The paired block embedding puts the inverse transpose in reverse order
on the dual coordinates. The ambient character reads the first \(n\)
adjacent entries, so that boundaries between blocks contribute zero.
The statement concerns the character formula even for the trivial
additive character. Genericity requires nontriviality.
