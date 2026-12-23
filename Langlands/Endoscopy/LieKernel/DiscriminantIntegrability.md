# Logarithmic weights and the Lie algebra discriminant

Let $G$ be connected reductive over a characteristic-zero nonarchimedean local field $F$. On the regular semisimple locus put
$$
\delta(X)=|D^G(X)|_F^{1/2},\qquad \ell(X)=\max(1,-\log |D^G(X)|_F).
$$
Here $D^G(X)$ is the determinant of $\operatorname{ad}(X)$ on the quotient by the Lie centralizer of $X$.

`DiscriminantIntegrabilityStatement` asserts the following for every integer $n\geq 0$ and arbitrary additive Haar measures in the indicated spaces.

* On every compact subset of the ambient Lie algebra, $\ell(X)^n/\delta(X)$ is integrable.
* On every compact subset of the Cartan centralizing a regular semisimple element, $\ell(X)^n$ is integrable for the Cartan measure.

Each integrand is extended by zero outside the regular semisimple locus, including for $n=0$. In particular the first bound applies to the majorant in [the Fourier density estimate](Density.md) with the first argument fixed. In Cartan integration the Weyl Jacobian and normalized orbital integral account for the discriminant, leaving the second weight.

These are the two estimates recalled in J.-L. Waldspurger, *Une formule des traces locale pour les algèbres de Lie p-adiques* (1995), II.1, p. 46, with the conventions of I.5–I.6, pp. 45–46. The formulation uses compact sets, each contained in a compact open set, and arbitrary positive Haar normalizations. It uses Cartans given as Lie centralizers of regular elements.
