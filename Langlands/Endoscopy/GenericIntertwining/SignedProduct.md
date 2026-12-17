# Pair and single-block inversion products for classical groups

AGIKMS, *Local intertwining relations and co-tempered A-packets of classical
groups*, arXiv:2410.13504v3, §2.5, pp. 44–48, reduce the scalar to products over
$\operatorname{inv}_1(w)$ and $\operatorname{inv}_2(w)$. This module proves
the finite cancellation in a commutative group by reordering full products.

A signed index has an absolute index in `Fin m` and a Boolean sign, true for
negative. A signed permutation sends $+i$ to $\pm\sigma i$ according to its
sign at $i$ and commutes with negation. For $i<j$, the pair $(+i,\pm j)$ is
inverted if the following test holds. When $\sigma i<\sigma j$, the image of
$i$ must be negative. When $\sigma j<\sigma i$, the image of $\pm j$ must be
positive. `inverted_iff` proves equivalence with the three clauses on p. 45.
The single-block inversion test is negativity of the image of $+i$.

The intended weights on signed indices, with $\tau_{-i}={}^c\tau_i^\vee$, are
$$ W(x,y)=L(1,\phi_{\tau_x}\otimes\phi_{\tau_y}^\vee),\qquad
D(x)=L(1,\phi_{\tau_x}\otimes\phi_{\pi_0}^\vee)L(1,\phi_{\tau_x},R). $$
The first product uses $W(y,x)/W(x,y)$ and the second uses $D(-i)/D(i)$.
The identification with the source's $A$ and $B$ uses tensor symmetry and
the local-factor conjugation identities on pp. 45–46. The proof assumes
$W(-x,-y)=W(y,x)$ at distinct absolute indices and explicit transport of the
weights. It does not establish those identities for Langlands parameters.

For each $i<j$, group the two weights as $W(i,j)W(i,-j)$. Compare this
product with the transported one for the sorted images of the absolute
indices. The sign of the second index has no effect on the grouped weight,
since it merely interchanges the factors. For increasing images the quotient
is one or the product of both inversion ratios, according to the sign of the
first image. For decreasing images exactly one ratio remains, as determined
by the sign of the second image. `pair_ratio` proves these four cases.
Reindexing by `InversionProduct.prod_reorder` gives `pairProduct_eq` as a
quotient of full products. Similarly `singleProduct_eq` follows by reindexing
$\prod_i D(i)$ by $\sigma$. When the signed action preserves the weights,
`stable` gives both products equal to one. These are scalar identities and
leave the separate translation of the source functional in the exceptional
orthogonal case unchanged.
