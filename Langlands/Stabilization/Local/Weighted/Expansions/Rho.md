# The orbital coefficient of a lattice class

The definitions implement the linear extension of Mœglin–Waldspurger,
*Stabilisation de la formule des traces tordue*, vol. 1, II.3.2,
printed pp. 279–282, especially (5) on p. 282. Fix Haar measures to
identify the measure lines with the scalars.

Let $A.Q$ be the invariant test quotient on the Levi and take $L$ to
be the filter of regular indices at the prescribed semisimple class
$\mathcal O$. Write $D=\texttt{geometricAt}\ A\ L$ for the geometric
distributions there. Given restriction $r:T\to A.Q$ of ambient tests,
`orbitalTest` pairs $f$ with $\gamma$ by $\gamma(r(f))$. Its common
kernel `orbitalAnn` in $D$ is $\operatorname{Ann}^{\tilde G}_{\mathcal O}$
for induction defined by transposition.

Take an orbital basis $B_i$ of $D$ with the fixed orbital normalizations.
For the restricted characters $S$, relative rank $n$ and lattice $J$,
`rhoJ` is the linear map defined on the basis by
$$
 B_i\longmapsto
 \left[\sum_{C\in\texttt{basesIn}(S,n,J)}
 b_i(C)\prod_{\alpha\in C}\log|\alpha(a)-\alpha(a)^{-1}|_F\right]
 \otimes \overline{B_i}
 \quad\in U_J\otimes_{\mathbb C}
 (D/\operatorname{Ann}^{\tilde G}_{\mathcal O}).
$$
The brackets take the germ at one modulo local Haar-null sets. The
absolute value is residue-normalized. The proof argument `hb` witnesses
membership of these class sums in $U_J$, the inclusion of
`BasisRegroupingStatement`. The map accepts the weight function explicitly.
For (5) it is `basisWeight` for the orbit, the covolume times the product
of pairing signs. For the correction family with both root signs the
weights in `CoordinateExpansionStatement` include $2^{-n}$.

`inverseRhoJ` multiplies this map by $(-1)^n$, as in the inverse
expression (3) on p. 281. The display (5) does not include this extra
sign. The two maps therefore keep separate the scalar conventions for
the same input weights.
