# Reversing products of pairwise weakly unlinked segments

`KPMultisegmentOrdering.IsPairwiseWeaklyUnlinked` requires that the segments in
any two distinct positions of the enumeration are weakly unlinked. This is the
pairwise hypothesis in the irreducibility step of Kaplan, Lapid and Zou's proof
of Theorem 7.5. Weak precedence implies weak linkage, so both the enumeration
and its reverse satisfy the precedence condition. Reversal also preserves the
unordered multisegment.

`IsKPInducedProduct.exists_reverse` constructs a product of the reversed family
of irreducible inducing factors in positive rank. The given product shows that
the central character is genuine and that its value at a scalar power lift is
the product of the values for the factors. Reindexing this scalar product
preserves the compatibility condition in Kaplan, Lapid and Zou, §5.2. The
existence result for metaplectic tensor products yields the reversed product
at the same central character.

`IsPairwiseWeaklyUnlinked.isKPInducedProduct_reverse` applies enumeration
independence to the two products. It assumes the product calculus, the
commutation criterion for irreducible products, orientation of weak linkage,
and a coherent choice of segment representations with irreducible weakly
unlinked two-segment products. Transport along the resulting isomorphism shows
that the original representation itself realizes the reversed induced product
with the reversed family of its inducing factors. This establishes the reversal
used before the Jacquet multiplicity argument of Mínguez–Sécherre,
Corollaire 7.32.

- E. Kaplan, E. Lapid and J. Zou, *Classification of irreducible representations of
  metaplectic covers of the general linear group over a non-archimedean local field*,
  Represent. Theory 27 (2023), §5.2 and p. 1084. [DOI](https://doi.org/10.1090/ert/659)
- A. Mínguez and V. Sécherre, *Représentations lisses modulo ℓ de GLₘ(D)*,
  Duke Math. J. 163 (2014), §7.3.5, pp. 855–856 (Corollaire 7.32).
