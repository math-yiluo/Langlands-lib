# Separation of finite expansions in shifted Γ₁ products

Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*,
vol. 2, IX.5.15, printed pp. 1085–1091, prove that interpolation by
holomorphic tuples and holomorphy of the associated sums outside a finite
exceptional set of affine subspaces force the first component in
\(U_{\tilde M}^{\tilde G}\) to vanish. `GammaOneSeparationStatement`
uses their finite expansion on pp. 1086–1087. It includes the stronger
coefficient conclusion established in their proof.

Fix a finite component set \(J\), a distinguished \(j_0\), and

\[
 u_j(z)=\sum_{b\in B_j}c_{jb}\prod_{(f,y)\in b}\Gamma_1(f(z)+y).
\]

The complex linear forms are continuous. The pairs in all products belong
to a common finite set \(A\). The products have the same positive length
\(n\), the dimension after quotienting by the common central directions
in the motivating case. Each \(y\) is imaginary and \(\Re f(v)>0\) for
a common \(v\). This is the orientation by a positive chamber allowed by
evenness of Γ₁. `GammaMonomial` forgets ordering and \(B_j\) collects
equal products up to permutation. Coefficients may be zero.

For each \(b\in B_{j_0}\), `GammaCoordinates` asks for an enumeration
\(p_i=(f_i,y_i)\) of \(b\), directions \(E_i\) with
\(f_i(E_j)=\delta_{ij}\), and a positive integer \(D\) such that for
each \((f,y)\in A\)

\[
 f=\sum_i f(E_i)f_i,\qquad D f(E_i)\in\mathbb Z.
\]

These are the coordinates and common denominator of (6). In the quotient
description one can lift the dual basis to the original space, since the
forms are insensitive to the central directions. The exceptional set is
given by a finite list \(H\) of equations \(h(z)+y=0\), each with
\(h(E_i)\ne0\) for some \(i\). This uses the enlargement to hyperplanes at
the start of the source proof.

At every point outside those hyperplanes, `GammaOneSelectorAt` requires
analytic germs of multipliers taking the values \(\delta_{jj_0}\)
and an analytic representative of their weighted sum on the common
regular locus. In particular the tuple supplied at that point by (1)
and its holomorphic sum suffice. The conclusion is \(c_{j_0 b}=0\) for
every \(b\in B_{j_0}\), hence \(u_{j_0}(z)=0\) for every \(z\) using
`gammaOneReg` for the factors. This formulation assumes the finite
oriented expansions and their coordinate data explicitly.
