# Twisted centralizers in rank one

Specialize the signed conjugate inverse transpose of Atobe–Gan–Ichino–Kaletha–Mínguez–Shin, *Local intertwining relations and co-tempered A-packets of classical groups*, arXiv:2410.13504v3, §1.4, p. 18, to $\mathrm{GL}_1(E)$. For an $F$-algebra automorphism $\sigma$ the homomorphism `Langlands.Endoscopy.rankOneNorm` sends $x$ to $z\sigma(z)\in E^\times$, with $z=\det(x)$. It uses the product in $E$ even when $\sigma$ is the identity.

Assume $\sigma^2=1$. Taking determinants in the twisted orbit map gives

$$\det(x^{-1}\delta\theta(x))=\det(\delta)\,(z\sigma(z))^{-1}.$$

`det_twistedConj_one` uses the determinant of the signed inverse transpose and computes the determinant of the entrywise automorphism from the unique matrix entry. Since the determinant is injective in rank one, cancellation gives `twistedCentralizer_one`, identifying the full twisted centralizer at every $\delta$ with the kernel of `rankOneNorm`.

* For trivial coefficient action `mem_split_twistedCentralizer_one` gives $z^2=1$.
* For $\mathbb C/\mathbb R$ and complex conjugation `mem_complex_twistedCentralizer_one` gives $\operatorname{normSq}(z)=1$, the unit circle equation defining $\mathrm U(1)$. This uses $z\overline z=|z|^2$ and injectivity of the real inclusion.

Both computations use `Langlands.TraceFormula.twistedCentralizer`. They concern the group of points, with no assertion about Haar normalization or transfer of tests.
