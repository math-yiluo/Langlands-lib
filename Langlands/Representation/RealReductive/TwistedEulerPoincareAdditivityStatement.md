# Twisted Euler–Poincaré numbers on a stable filtration

Fix a real reductive group, an involution of the form $g\mapsto s(g)^{-1}$ and a finite-dimensional coefficient representation with compatible involutive twist. Let $S$ be a closed subrepresentation of an admissible Hilbert representation $V$, stable under the intertwining involution $I$. Model the quotient by $S^\perp$ with the compressed action. The twists on the subrepresentation and quotient are the corresponding compressions of $I$.

`TwistedEulerPoincareAdditivityStatement` assumes finite length of the three Harish-Chandra modules and takes the restrictions of the twists to those modules as data. It gives twisted Euler–Poincaré numbers $a$ and $b$ for the subrepresentation and quotient, with $a+b$ a twisted Euler–Poincaré number for $V$. This is the single step of additivity along a finite stable filtration.

The statement is a consequence of the compact trace formula in J.-P. Labesse, *Pseudo-coefficients très cuspidaux et K-théorie*, Math. Ann. 291 (1991), Proposition 12 and its proof, pp. 615–616. Its formulation uses the canonical Harish-Chandra actions and the coefficient convention of `TwistedEulerPoincarePrincipleStatement`.
