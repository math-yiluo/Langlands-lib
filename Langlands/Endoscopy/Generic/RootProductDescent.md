# Leading terms of a restricted root product

`RootProductDescentStatement` compares the entire $\Delta_{II}$ of
[`SimultaneousTransfer.RootProduct`](../SimultaneousTransfer/Bifactor.md)
with a product in Lie coordinates. It derives this comparison from the
single-character calculation in [RootExponential](RootExponential.md)
and the symmetry that exchanges a character with its inverse.

Let $F$ be a field of characteristic zero. A `RootChart` consists of a
finite extension $K/F$ with a complete nontrivial ultrametric norm, a
unit $z$ of $K$, and a continuous complex character $\chi$ of $K^\times$.
Some automorphism of $K$ over $F$ must send $\chi$ to its inverse. This
condition is suited to a symmetric root with an automorphism exchanging
the root and its negative. It also holds for the trivial character.
It implies $\chi(t)^2=1$ for $t\in F^\times$.

There is an open neighborhood $U_C$ of zero for each chart $C$. Take
any root product $R$ over $F$ and $t\in F^\times$. A `RootCoordinates`
family assigns to each orbit $j$ a chart $C_j$, a coordinate $y_j$ in
its field and a unit $a_j$. `Displays` requires $t^2 y_j\in U_{C_j}$
and an $F$-embedding of the field of the $j$-th term into the field of
$C_j$. The embedding must take the norm of the term to
$z_j\exp(t^2 y_j)$ and the a-datum to $a_j$. The character of the term
must be the pullback of $\chi_j$.

Under these conditions all the leading arguments
$L_j=\mathrm{rootLinearArgument}(b_j,s_j,z_j,a_j,y_j)$ are nonzero
(`Regular`). Here $b_j,s_j$ are the type flag and dual norm of the
actual term. Its value equals $\chi_j(L_j)$ and hence
$$
 R.\mathrm{deltaII}=\prod_j\chi_j(L_j).
$$
The right side is `RootCoordinates.product`. The result allows zero
coordinates when the corresponding root arguments are nonzero at the
base norm value. The neighborhoods can be chosen before the product,
embeddings or scale. Realizing the charts on the matching locus and
comparing the remaining transfer factor terms are separate questions.
