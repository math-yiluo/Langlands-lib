# Rational existence and uniqueness of the canonical root form

`CanonicalRootFormStatement` derives the comparison of the canonical bracket form and the invariant quadratic form in Appendix D.3 of Atobe, Gan, Ichino, Kaletha, Mínguez and Shin (arXiv:2410.13504v3, pp. 185, 187).

Work over a characteristic-zero Galois extension $K/F$ with a connected reductive group over $K$, a split maximal torus, and its root datum. Take a finite set $R$ of roots stable under negation and under a given Galois action on the character lattice. Assume a symmetric invariant pairing $\beta$ on the Lie algebra, nonzero generators $E_\alpha$ of the root lines in $R$, and even equivariant units $b_\alpha=\beta(H_\alpha,H_\alpha)/2$. For each automorphism $\sigma$ assume a map of the Lie algebra taking the generators to their translates and transforming the pairing by $\sigma$. Embed $W$ linearly over $F$ into the $K$-span of the generators with pointwise fixed image.

There exists a unique quadratic form $Q$ on $W$ over $F$ satisfying `IsBracketRootForm` for this embedding. There also exists a quadratic form $q$ over $F$ with $2q(w)=\beta(w,w)$ after extension to $K$, identifying vectors with their images. There are even equivariant units $c_\alpha$ and equivariant separating $F$-linear coordinates $P_\alpha:W\to K$ on $R$ giving the simultaneous expansions over $K$
$$
 2Q(w)=\sum_{\alpha\in R} c_\alpha P_\alpha(w)P_{-\alpha}(w),\qquad
 2q(w)=\sum_{\alpha\in R} c_\alpha b_\alpha P_\alpha(w)P_{-\alpha}(w).
$$
The bracket characterization refers to the embedding and the root spaces, independently of the chosen generators. The embedded space may be a proper subspace. Applying the full root-space Weil-index formula also requires the appropriate dimension and local field hypotheses.
