# Levi weights in the descent of compact type traces

`FaceDescentStatement` identifies and sums the Levi terms of
`BlockDescentStatement`. It is a step toward the descent used in Mœglin
and Waldspurger, *Stabilisation de la formule des traces tordue*, vol. 1,
V.1.2, p. 471. The correction follows Arthur, *Canonical normalization
of weighted characters and a transfer conjecture*, §2.

Fix a Levi space $a$ for $R$, correcting roots $A\subset R$ nonzero on
$a$, opposite factors $r_\alpha,s_\alpha$ for $\alpha\in A$, and a real
coordinate $x\in a^*$ of an imaginary parameter. On each finite-dimensional
compact type $H_i$ assume unitary chamber maps $N_{i,S}$ with analytic
vector orbits and rank-one transitions. Write $C_{i,S}$ for the corrected
chamber block based at $x$ and $U_i$ for any endomorphism of $H_i$.

For a face $Q$ let $R_Q$ be the roots in neither $Q$ nor $-Q$.
`leviBlockWeight` is the continued weight $V_i(Q)$ for $R_Q$ using
$S\mapsto N_{i,Q\cup S}$ and only $A\cap R_Q$. With the denominators
of $R_Q$, the operator sum of the **full** blocks $C_{i,Q\cup S}$ tends
in norm to $V_i(Q)$ through regular displacements at zero. Indeed, the
extra factors from $A\cap Q$ are common to all these chambers and tend to
one, including at singular $x$ by regularization of the quotient. Thus the
scalar face weight of $\operatorname{tr}(C_{i,S} U_i)$ equals
$\operatorname{tr}(V_i(Q) U_i)$.

Now take a Levi space $b\subset a$ and coarse maps $M_{i,Q}$ compatible
with the fine maps by induction in stages as in `BlockDescentStatement`.
Let $W_i$ be their weight at zero with the retained translated factors.
For a generic offset $\xi\in a\cap b^\perp$, write $q_L$ for the descent
section and $d_L$ for `dDescent` with central space $z$, the measure factor
of $a\cap b^\perp$ and $a\cap L^\perp$ in $a\cap z^\perp$. Suppose
$\sum_i \operatorname{tr}(V_i(q_L)U_i)=J_L$ in the sense of `HasSum`
whenever $L\in\mathrm{leviSpaces}(R,a)$ and $d_L\ne0$. Then
$$
 \sum_i \operatorname{tr}(W_i U_i)=\sum_{L\in\mathrm{leviSpaces}(R,a)} d_L J_L
$$
with the same summation convention. This uses a finite linear combination
of convergent sums. The statement leaves the realization of the maps by
group intertwiners and the interpretation of $J_L$ on constant terms to
separate arguments.
