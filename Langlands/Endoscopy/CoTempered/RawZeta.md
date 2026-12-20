# Segment quotients before reflection

In Atobe–Gan–Ichino–Kaletha–Mínguez–Shin, *Local intertwining relations and co-tempered A-packets of classical groups*, §7.3, pp. 126–127, the calculation of the left side rewrites a product of elementary zeta quotients by reversing the GL weights. This module records the rational function **before** that change of index. With $R=\sqrt q$, $A=R^a$, $B=R^{d-1}$ and $T=\exp(-s\log q)$ the function for $z=q^{-\mu}$ is

$$
 \left(\frac{-A}{RzT}\right)^{d-1}\frac{1-zT B/A}{1-zT/(AB)}.
$$

Here $a$ is twice the center of a string of length $d$. The formula comes from comparing the singles of the string to the single Deligne block centered there. `RawZetaStatement` concerns the resulting elementary functions. It does not identify them with normalized gamma factors.

For $q>1$ it asserts three identities or properties.

* The function is nonzero sufficiently close to zero off zero for $z\ne0$.
* The product at center $a/2$ for lengths $1$ and $2y+1$ equals the product for lengths $y+1$ with centers $(a\pm y)/2$. This is the elementary identity behind the replacement in Lemma 7.2.2(2), including $y=0$.
* Over a finite spectral multiset and the $n$ doubled GL weights $2i+1-n$, the product equals `zetaBlock`. The denominator changes under reflection $a\mapsto-a$.

The two equalities are pointwise with Lean's total division, including at zeros of factors. Cancellations to form quotients require the punctured nonvanishing statement. Empty products are allowed. At length zero the definition uses truncated subtraction and carries no representation-theoretic interpretation.
