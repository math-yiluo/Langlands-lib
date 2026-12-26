# The rational constant term by compact inversion

Mœglin and Waldspurger, *Stabilisation de la formule des traces tordue*, vol. 2,
IX.5.3, printed p. 1067 (PDF p. 507), characterize
$\phi^{\mathrm{rat},\tilde G}_{\tilde M}$ by its tempered height coefficients.
`RationalPhiStatement` gives a construction from compact Paley–Wiener inverses
and a conditional form of their proposition. We fix the Haar measures, as in
the first formulation there.

## Test spaces

Use $M$ for the manifold $\tilde M(\mathbb R)$, $A$ for the real height space,
$H:M\to A$ for the smooth height map and $N\subset C_c^\infty(M)$ for the
common kernel of the strongly regular orbital integrals. Lean takes $N$ as a
parameter, assumed closed and preserved by multiplication by $b\circ H$ for
every compact smooth $b$ on $A$. Write $Q_c=C_c^\infty(M)/N$.
`heightQuotient` is the space $Q$ of almost compact tests modulo those whose
every height cutoff belongs to $N$, using `WeightedReal.almostCompactKernel`.
In the orbital setting this realizes the quotient $I_{ac}$ when an orbital
integral of a height cutoff is the original orbital integral times the cutoff
at that height. Indeed, evaluation with a cutoff equal to one there detects the
original integral. This identification for specific orbital integrals is not
part of the statement.

Write $q_b:Q\to Q_c$ for the class obtained by cutting off by $b$, and $m_b$
for the corresponding operator on $Q_c$. These are the coordinates of
`WeightedReal.quotientCutoffs` and the induced maps on the compact quotient.
`finiteAlmostCompact` consists of tests whose translates by a family $r$ belong
to a common finitely generated subspace. Taking all pairs of left and right
translations gives the two-sided finiteness condition of IX.5.3. Its image in
$Q$ is `finiteHeightQuotient`.

## Spectral data and inversion

The source $C$ is a topological complex module parameter. The intended input
is `WeightedReal.almostCompact` for $\tilde G(\mathbb R)$ with its cutoff
topology. The index $\pi$ ranges over a type $P$ modeling the tempered
distributions on $\tilde M$. The linear forms $J_{\pi,X}$ on $C$ stand for the
rational weighted characters at height $X$ of IX.5.2. For fixed inducing data,
`RationalHeight` describes this integral and its extension. Here the family on
the entire index set is supplied.

Assume the compact spectral pairings $I_{\pi,X}$ separate $Q_c$ and satisfy
$I_{\pi,X}(m_b a)=b(X)I_{\pi,X}(a)$. For each $b$, assume given a continuous
linear compact inverse transform $L_b:C\to Q_c$ with
\[
   I_{\pi,X}(L_b f)=b(X)J_{\pi,X}(f).
\]
These are the compact inversion inputs to the argument of [81] §6.4 cited by
MW. In particular, constructing these transforms for the actual representations
and proving their continuity are hypotheses. No compatibility among the $L_b$
is assumed.

The map `rationalPhi` applies a linear left inverse of $q=(q_b)_b$ to the family
$(L_b f)_b$. The arbitrary zero branch in its definition concerns a noninjective
$q$ and is excluded by `WeightedReal.cutoffQuotient` under the hypotheses.
This theorem also identifies the range of $q$ by compatibility under further
cutoffs. By spectral separation $m_d L_b f=m_b L_d f$, so the construction is
independent of the choice of left inverse. It defines a continuous linear map
$\Phi$ with $q_b\Phi=L_b$ for every $b$.

Choose $e_X\in C_c^\infty(A)$ with $e_X(X)=1$. Then `heightPair` on $Q$ is
$a\mapsto I_{\pi,X}(q_{e_X}a)$. The resulting identity
\[
   I_{\pi,X}(q_{e_X}\Phi f)=J_{\pi,X}(f)
\]
characterizes $\Phi$ among all linear maps. Indeed compatibility and cutoff
covariance recover each compact coefficient by multiplication by $b(X)$.

## Finite types

Take $S$ to be the finite tests on the source, $D\subseteq P$ the elliptically
induced indices used in IX.5.3, and `occurs` the occurrence of a $K_M$-type in
an index. The last assertion assumes that for each $f\in S$ there is a finite
set of types such that $J_{\pi,X}(f)$ vanishes for all $X$ whenever $\pi\in D$
contains none of them. It also assumes the Paley–Wiener implication cited in
IX.5.3 for $Q$, that this spectral vanishing for a class implies membership in
`finiteHeightQuotient`. The spectral identity then shows that $\Phi$ takes
$S$ into this subspace. The statement treats the restriction of types and the
Paley–Wiener implication as external inputs.
