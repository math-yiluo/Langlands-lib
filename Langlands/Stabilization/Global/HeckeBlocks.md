# Assembly of proper products and Levi parameters

`HeckeBlocksStatement` isolates the parameter calculation in Arthur, *The endoscopic classification of representations*, §3.4, pp. 149–151, (3.4.8)–(3.4.10), and Mok, *Endoscopic classification of representations of quasi-split unitary groups*, arXiv:1206.0882v5, §4.3, p. 94, (4.3.11)–(4.3.17). In the unitary comparison use conjugate duality throughout. See `HeckeComparison` for the comparison lemma and its Memoirs numbering. The block calculation is a derived implication from the local formulas in these expansions.

Write `P` for the ambient `HeckeParameter` of positive degree $N$ over $K$, with base field $F$. `P.Occurs t c` means that **one** self-dual parameter has both labels. `P.Separates` is the ambient Satake input from the classification programme. For almost every $v$ of $F$, equality of the characteristic polynomials in all standard summands over $w\mid v$ implies conjugacy of semisimple Frobenius lifts under the dual group. In each summand use the power given by the residue degree. This hypothesis is only needed on the ambient linear group.

For a sum of blocks `s`, `P.arch s` shifts each cuspidal weight by the half-sum of positive roots and adds each exponent of the Arthur factor. `P.poly s` multiplies the corresponding characteristic polynomials, scaling Frobenius by $q_w^{-e}$ for exponent $e$. Both formulas make sense before imposing self-duality. `P.Reads t c a p` asks for the following two local comparisons.

* For $d$ complex embeddings and the combined shifted multisets $a_j$, put $m=(dN)^{-1}\sum_j\sum_{z\in a_j}\operatorname{Im}z$. The required radius is $t=(d^{-1}\sum_j\sum_{z\in a_j}(\operatorname{Im}z-m)^2)^{1/2}$. The single projection takes place after combining the coordinates. This uses `NormOneLeviInduction.imaginaryInfinitesimalNorm` with the ambient normalization.
* Some compatible representative of $c$ gives the polynomial $p_w$ on the standard summand at every $w\mid v$ for almost every $v$. The equality is required for every lift of that representative.

For the coordinates and polynomials of an ambient parameter $\psi$, the first conclusion identifies these conditions with $t=t(\psi)$ and $c=c(\psi)$. The remaining conclusions concern the two sources of proper terms.

* `ProductBlocks` has two self-dual summands $s,r$ of **positive** complementary degrees. Its local formulas use multiset union and polynomial multiplication. The resulting parameter has underlying sum $s+r$.
* `LeviBlocks` uses $s$ of positive degree, its dual and a self-dual residual sum $r$, with $2\deg s+\deg r=N$. The corresponding parameter is $s+s^\vee+r$. The residual sum may be empty, and $s$ need not be self-dual.

Both conclusions give $\deg s,\deg r<N$ and identify both labels. Consequently neither proper pattern is possible when `P.Occurs t c` fails. A same-degree companion is outside these patterns. The classification programme supplies the GL blocks and the lower-degree parameter identifications in applications. The standard embedding, including any character twists, and normalized induction must give the displayed local formulas. No induction hypothesis on the ambient discrete spectrum is needed for this implication.
