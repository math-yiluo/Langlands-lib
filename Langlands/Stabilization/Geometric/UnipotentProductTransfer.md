# Transfer of one contracted product

In Arthur, *A stable trace formula I. General expansions*, §8, p. 105,
(8.1), the value $r_M^G(\ell)$ on an extended endoscopic class is the
sum of the ordinary values $r_M^G(k)$ against the transfer row of $\ell$.
`transferredIntegral` makes this sum using the given finitely supported
row. For the full group and the ordinary unit integral, `transferredIntegral_unit`
identifies it with stable evaluation of the unit by the transfer law.

The factorization used in §10, p. 140, in passing from (10.13) to ordinary
rows has a version for one product. For $\delta\times\ell$ in part $q$,
assume `ProductTransfer`, the identity

$$
\Delta(\delta\times\ell,\mu\times k)=\Delta(\delta,\mu)\Delta(\ell,k).
$$

Here the rows on both sets of places are those of the distribution bases.
The identity is an explicit local compatibility of their normalizations.
Equality on decomposable tests alone is not used to infer equality of
these coordinates.

`contract_product` identifies the product coordinates of the extended
basis vector with the corresponding entries of the transfer row. It
then separates the two sums, using their individual finite supports.
The answer is the transferred integral times `transferImage`, which sends
the old row through the specified map on ordinary basis vectors.
For the projection to a part, `transferImage` recovers the endoscopic
basis vector in that part and is zero on the other parts. For a proper
Levi it gives `LeviInduction.indΔ`. If all the product entries of a row
are zero, `contract_eq_zero_of_vanish` applies even without a product
presentation. The results do not assume that every extended basis vector
is a product or establish the weighted fundamental lemma (8.2).
