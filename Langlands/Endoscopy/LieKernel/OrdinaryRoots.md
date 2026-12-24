# Root compatibility for ordinary endoscopy

Let $C$ be an [ordinary context](../LieTrace/OrdinaryGeometry.md) with pinned
cocharacter isomorphism $\ell:Y_H\to Y_S$ over the splitting field.
`LieTrace.OrdinaryContext.CarriesRoots` requires that for every root index $i$
of $H$ there be **one index** $j$ of $S$ satisfying both
$$
\ell(\beta_i^\vee)=\alpha_j^\vee,\qquad
\langle\beta_i,y\rangle=\langle\alpha_j,\ell(y)\rangle
\quad(y\in Y_H).
$$
This is the root and coroot condition of
[`TransferFactor.IsRootSubpairing`](../TransferFactor/DeltaIIITwo.md)
expressed by evaluation, using $\ell$ to identify the cocharacter lattices
and the dual identification on characters. The `positive` field of
`TransferFactor.IsCompatibleDualTori` only compares positive coroots.

## Why the two equalities go together

The reflection formula gives
$$
\ell(s_i y)=\ell(y)-\langle\beta_i,y\rangle\ell(\beta_i^\vee)
           =s_j\ell(y).
$$
Thus a Weyl-invariant form on the split Cartan of $S$ pulls back to a
Weyl-invariant form for $H$. This is the normalizer argument in
J.-L. Waldspurger, *Une formule des traces locale pour les algèbres de Lie
p-adiques* (1995), VIII.6, pp. 88–89, especially the last paragraph of p. 89.
The predicate isolates this part of the argument. Galois invariance and
extension of the form to the full Lie algebra are separate issues.
