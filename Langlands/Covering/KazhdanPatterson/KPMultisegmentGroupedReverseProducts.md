# Regrouping an unlinked multisegment product in both orders

`KPMultisegmentOrdering.append` concatenates two enumerations of
positive degree. More generally, reversing the concatenation of the
enumerations over a block shape reverses the order of the blocks and the
order of each enumeration.

In positive total degree, fix a coherent choice `R` of segment
representations with irreducible products of weakly unlinked pairs.
Assume `KPProductCalculus`, `KPProductCommutationProperty` and
`KPWeakLinkOrientation` for the cover family. Suppose the concatenated
enumeration is pairwise weakly unlinked and each group has an
irreducible chosen product at its own central character. Then a chosen
product of the concatenation at \(\omega\) realizes the product of those
group representations in both block orders at \(\omega\).

Induction in stages and coherence compare the original induction with
induction of the prescribed group products. The scalar character
condition realizes the reversed fine enumeration at \(\omega\), and
enumeration independence identifies its product with the original
representation. Irreducible product commutation also realizes each
group product along its own reversed enumeration. Regrouping the
reversed fine enumeration gives the reverse order of the prescribed
group products. With two groups the identity maps give the embedding
and reversed quotient in `IsKPSubrepresentationAndReverseQuotient`.

The regrouping uses induction in stages and enumerations of unlinked
segments as in the reduction of Mínguez and Sécherre,
*Représentations lisses modulo \(\ell\) de \(\mathrm{GL}_m(D)\)*,
Corollary 7.32, §7.3.5. The covered product and its character are
the constructions in Kaplan, Lapid, and Zou, §5.1 and §7.1.
Proposition 5.2(4)–(5) gives associativity and irreducible product
commutation.
