# Twisted trace for one cycle of Levi factors

The permutations and flips of GL blocks in AGIKMS, *Local intertwining relations and co-tempered A-packets of classical groups*, arXiv:2410.13504v3, §1.10 p. 30, enter the fixed-class sum of §D.2 p. 181. `Langlands.Endoscopy.Tempered.CycleExtensionStatement` is an internal generalization of `BaseChange.cyclicExternalTensorTrace` for the spectral side of this comparison. It applies once a cycle has been put in coordinates with a single twist at the end.

Let $\rho$ be an admissible representation on $V$ with $T\rho(g)=\rho(\theta(g))T$ for an invertible linear operator $T$. Use $m+1$ copies of $\rho$ with the product of the given Haar measures. The specified automorphism of the product sends $(g_0,\ldots,g_m)$ to $(g_1,\ldots,g_m,\theta(g_0))$. The statement supplies an intertwiner $A$ acting by the corresponding shift and applying $T$ at the last output. Every product of copies of a functional fixed by $T$ is fixed by $A$.

For a pure test tensor the asserted twisted trace is

$$
\operatorname{tr}\bigl((\rho(\psi_0)\otimes\cdots\otimes\rho(\psi_m)) A\bigr)
=\operatorname{tr}\bigl(\rho(\psi_0*\cdots *\psi_m) T\bigr).
$$

Indeed the last factor in the cyclic trace calculation becomes $\rho(\psi_m)T$. This operator still has range in any finite-dimensional space containing the images of the integrated factors. The order agrees with `BaseChange.convolutionProduct`, including the case $m=0$.

`CycleMatch` takes the complex span of pairs consisting of a product test and a value matched to its ordered convolution on one factor. If every single-factor test has a match and each matched value equals its twisted trace for $T$, the statement gives both properties for `CycleMatch` and $A$. Product tests span the test space, so this applies to arbitrary tests on the cycle. Identification of this relation with values of endoscopic transfers requires a separate orbital integral calculation. The statement does not assume a multiplication law for paired extensions.
