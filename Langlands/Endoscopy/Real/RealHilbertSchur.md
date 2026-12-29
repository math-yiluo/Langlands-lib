# Schur orthogonality on the Hilbert space

Let $\pi$ be an irreducible unitary representation on a complex Hilbert space and $\mu$ a measure invariant under right translations and inversion. Suppose all matrix coefficients $g\mapsto\langle x,\pi(g)y\rangle$ belong to $L^2(\mu)$. The inner product is linear in the second variable. The purpose of working with arbitrary Hilbert vectors is to allow expansions of trace class operators.

Write $A_x y$ for the coefficient as an element of $L^2$. For fixed $x$, the linear map $A_x$ is continuous by the closed graph theorem. Indeed convergence in $L^2$ gives a subsequence converging almost everywhere, while convergence in the representation space gives convergence at each group element for the chosen coefficient representatives. The limits agree almost everywhere.

Right translation by $g$ takes $A_x y$ to $A_x(\pi(g)y)$ and is isometric. Consequently $A_x^* A_z$ commutes with every $\pi(g)$. The unitary commutant theorem makes it scalar. Inversion of the integral exchanges the quadruple $(x,y,z,w)$ with $(w,z,y,x)$. Evaluating with $y=w=v\ne 0$ therefore determines the scalar from a diagonal coefficient and yields

$$
\int \overline{\langle x,\pi(g)y\rangle}\langle z,\pi(g)w\rangle\,d\mu(g)
= c\langle z,x\rangle\langle y,w\rangle,
\qquad c=\frac{\lVert A_v v\rVert_2^2}{\lVert v\rVert^4}.
$$

`schurFactor` writes the ratio using complex inner products. The norm of $A_x y$ is $\sqrt{|c|}\lVert x\rVert\lVert y\rVert$. The product is integrable by the $L^2$ inner product criterion. Applying Cauchy–Schwarz in real $L^2$ to the pointwise norms bounds the integral of its absolute value by $|c|\lVert x\rVert\lVert y\rVert\lVert z\rVert\lVert w\rVert$.
