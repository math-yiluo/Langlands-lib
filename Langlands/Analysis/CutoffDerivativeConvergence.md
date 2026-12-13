# Localizing uniform convergence of derivatives

`VanishingDerivativesOn g S` means that for every order $N$ and every $\varepsilon>0$, all sufficiently late terms $g_k$ have Fréchet derivatives of orders $0$ through $N$ bounded in norm by $\varepsilon$ at every point of $S$. The functions are defined on the ambient real normed space with values in the complex numbers.

For open $U,S$, suppose this condition holds on $U\cap S$ and the functions are smooth there. If $f$ is smooth with compact support contained in $U$, `VanishingDerivativesOn.cutoff` gives smoothness and the same convergence on $S$ for $f g_k$. This localizes estimates on a small part of an open cone while allowing the original functions to have arbitrary values off that part.

The proof uses the Leibniz bound for the iterated Fréchet derivative at each fixed order $j$. The sum of the derivative norms of $f$ with coefficients $\binom ji$ is continuous, hence bounded on its compact support. The bound times a uniform bound on the derivatives of $g_k$ through order $j$ suffices there. Outside the support, the product vanishes locally. The proof takes the intersection of the finitely many eventual estimates for $j\le N$.
