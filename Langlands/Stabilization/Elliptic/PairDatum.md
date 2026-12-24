# An elliptic Galois datum realizing a Kottwitz element

`PairDatumStatement` gives the dual datum in the existence argument of R. Kottwitz, *Stable trace formula: elliptic singular terms*, Lemma 9.7, p. 396. It uses the extension and ellipticity conditions of *Stable trace formula: Cuspidal tempered terms*, §§7.1–7.6, pp. 629–631.

Fix a dual model over a number field and an elliptic maximal torus $T$ with dual embedding $j$. Assume that $j$ carries the kernel of restriction to the dual of the simply connected preimage torus into the centre of the ambient dual group. For any element $\kappa$ of the Kottwitz group of $T$, there exist a `GaloisEllipticDatum` and a lift $u$ of $\kappa$ with semisimple element $s=j(u)$. The dual group of the datum contains the image of $j$. Over every Galois element $\sigma$ the extension contains a lift inducing $j(z)\mapsto j(\sigma z)$ on this image.

This combines the cocycle and closed subgroup conditions in a form usable for quasi-split realization. The lifts are individual elements of the extension. The conclusion imposes no compatibility of their choices under multiplication.
