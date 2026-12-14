# Normalized Weyl products in a torsion centralizer

This module derives the absolute Weyl factor comparison used in the reduction of the unit orbital identity of Kazhdan–Patterson, *Towards a generalized Shimura correspondence* (1986), §5. It treats the absolute discriminants independently of the signs in the corrected lift.

Let $F$ be a characteristic-zero nonarchimedean local field. Write a regular semisimple operator $g$ in coordinates on $\prod_i L_i^{d_i}$ as a product of matrices $B_i$ over finite extensions $L_i/F$ with compatible valuations. Suppose $x=(x_i)$ generates $\prod_i L_i$ as an $F$-algebra, $x_i^m=1$ for an integer $m$ of valuation one, and for some sequence of positive exponents $q_j$ the powers $B_i^{q_j}$ tend to the scalar $x_i$ for all $i$. Then `kpTorsionCoordinateWeyl` proves

$$\Delta_F(g)=\prod_i\Delta_{L_i}(B_i),\qquad
\Delta_K(h)=|D(h)|_K^{1/2},$$

with the residue-normalized absolute values and adjoint Weyl discriminant $D$.

`kpFactorModuleTopology` obtains the module topology on each factor from compatibility of valuations and finite dimensionality. The proof equips the algebraic closure of $F$ with the spectral norm. Each $F$-embedding of a factor field is continuous by finite dimensionality. The eigenvalue limit lemma of `KPTorsionRootSeparation` sends the convergence hypothesis to convergence of powers of the characteristic roots. Distinct images of the generator then give cross terms of norm one by `kpTorsionRootSeparation`. Applying `scalarCoordinateWeyl` gives an equality of spectral norms on elements from $F$, hence of valuations and of normalized absolute values. `TwistedLocalDescent.residueNormalizedAbsoluteValue_norm` converts each norm from a factor field to its own normalized absolute value. Taking square roots gives the formula.

For $F$ in `Type`, `kpTorsionCoordinateWeyl_pair` assumes that $n>0$, $g^n$ is regular semisimple and $(B_i^n)^{q_j}$ tend to the given scalars. It gives the product formulas simultaneously for $g^n$ and $g$. The coordinate relation passes to powers by induction, `kp_regular_of_power` gives regularity of $g$, and the second formula uses the exponents $n q_j$.
