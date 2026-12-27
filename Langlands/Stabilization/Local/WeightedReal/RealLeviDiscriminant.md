# Moving discriminants in a real twisted parabolic

`RealLeviDiscriminantStatement` states the discriminant identity behind the radical change of variables in Arthur, *The local behaviour of weighted orbital integrals* (1988), p. 255, formula (6.6). Take a real twisted Levi point $y$ and write $A$ for the differential on the radical of the automorphism induced by the ambient point $j(y)z$. If $\det(1-A^{-1})\ne0$, then

$$
|D^{\widetilde G}(j(y)z)|^{1/2}
= |D^{\widetilde M}(y)|^{1/2}
  |\det A|^{1/2}|\det(1-A^{-1})|.
$$

Both discriminants use `realDiscriminantRoot`, hence the semisimple part of the corresponding adjoint map and the quotient by its fixed subspace. The radical has no fixed vectors under the displayed hypothesis. The point in the Levi need not be semisimple or regular in the Levi. The formula gives the factors before changing the position of the fixed origin in the radical coordinate. It does not assert the determinant hypothesis for a particular family of perturbations.
