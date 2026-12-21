# Stable comparison from the transverse locus to the good open

Ngô, *Le lemme fondamental pour les algèbres de Lie*, §§8.8.3–6, compares the stable summands over the transverse open, then uses §7.8.3 to extend the comparison to the good open. This module combines the scheme torsor calculation and the extension argument. The inputs separate the comparison from the geometric assertions about the Hitchin fibration.

## Grading on the smooth open

Let $p:U\to\operatorname{Spec} k$ be smooth of finite type over a finite field, with $U$ connected. Fix a prime $\ell$ invertible in $k$ and a geometric point $t$ of $U$ valued in an algebraic closure of $k$. For an integer-graded lisse sheaf $A$ and a family $K$ of perverse sheaves, `TransverseModel d p t A K` requires that $K_i$ be isomorphic in the derived category to $C_{i-d}[d]$, where $C_{i-d}$ realizes the arithmetic monodromy semisimplification of $A_{i-d}$ at $t$. The indexing comes from placing $K_i[-i]$ in a complex. Its unique possible nonzero ordinary cohomology group is in degree $i-d$.

At every finite point assume [the two torsor realizations and the finite surjection on neutral groups](Transverse.md) for $A,B$. The lisse comparison gives a common family $C$ of monodromy semisimplifications. When $p$ is separated and smooth of relative dimension $d$, `exists_common_transverseModel` places each $C_{i-d}$ in degree $-d$ using [the perverse heart criterion](../Counting/PerverseLisse.md). This constructs a common model. For any two given models, `iso_on_transverse` uses uniqueness of lisse semisimplification and functoriality of the shift to give isomorphisms in the heart degree by degree. The uniqueness argument works for any fixed $d$ for which both models are given.

## Extension

Let $j:U\to X$ be open with $X$ of finite type over $k$ and $p$ the resulting structure map on $U$. Let $K,L$ now be graded perverse sheaves on $X$. Assume their restrictions by heart-preserving pullback give the respective transverse models. Assume [a support cover](SupportRestriction.md) with ambient schemes over a finite field or its algebraic closure of characteristic different from $\ell$. On each ambient scheme assume length induction in the perverse heart. For every degree of each family require an ambient lift on each member whose simple subquotients meeting that member have full ambient support.

`iso_on_good_of_transverse` obtains the isomorphism on $U$ in degree $i$ and applies `SupportCover.iso_of_supported_lifts` to extend it to $X$. This gives $K_i\simeq L_i$ for every $i$. The result leaves open the construction of the stable Hitchin complexes, their identification with the indicated models upon restriction, and verification of the cover, support and length hypotheses. It does not address extension from the good open to the entire anisotropic locus in §8.8.8.
