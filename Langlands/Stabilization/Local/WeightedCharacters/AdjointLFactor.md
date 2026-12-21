# Factorization of partial adjoint L-functions under transfer

`AdjointLFactorizationStatement` formulates the factorization step in
Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*, vol. 2,
X.4.1, pp. 1176–1177, including the meromorphic continuation obtained
from the terms on the endoscopic side. The last paragraph of the proof on
p. 1177 uses those terms by induction. Here their continuations are explicit
hypotheses. The unramified polynomial identities require no analytic input.

## Parameters and Euler factors

Retain the common matrix realization in `AdjointWeight`. The type `ι`
indexes places outside the finite set of omitted places, and `N i` is the
residue cardinality. Only Frobenius values of the unramified parameters
are needed. They are the elements `x i` of the endoscopic Levi L-subgroup,
viewed also in the Levi L-group by inclusion. The assertion allows any
such family whose matrix coordinates normalize the ambient dual group and
whose cocycle values centralize it. The single group `W` is the group
acting on the dual data, with each Frobenius mapped into it.

For a stable subspace $U$, `adjointEuler` uses
`Langlands.LocalFactor.eulerPolynomial` for the restricted action. Thus
its value at $z$ is

$$
 p_{U,i}(z)=\det(1-z\operatorname{Ad}(g_i)|_U),
 \qquad g_i=(x_i)_1.
$$

`HasPartialL N p L` requires a meromorphic function on the complex plane
and, in a right half-plane, nonvanishing of the denominators and of $L(s)$
and convergence

$$
 \prod_i p_i(N_i^{-s})^{-1}=L(s).
$$

`HasProd` takes the limit over finite subsets of the places. The half-plane
condition holds for all sufficiently large lower bounds on the real part.
This is equivalent to its holding for one such bound. The nonvanishing
conditions specify a region where the displayed reciprocals and product
have their usual meaning.

## The factorization

Let $V=\widehat{\mathfrak g}[\alpha]$. For $q=[z]$ modulo the kernel of
$\alpha$, let $P_q$ be `adjointPiece`. The centralizer description in
`AdjointWeightDecompositionStatement` identifies $P_q$ with the part of
$V$ commuting with the translated endoscopic element. The statement supplies
invariance for all the restrictions and a finite set $S$ consisting exactly
of the nonzero summands. For each place it asserts

$$
 p_{V,i}=\prod_{q\in S}p_{P_q,i}.
$$

If $L_q$ is a partial L-function for each $P_q$ with $q\in S$, then
$\prod_{q\in S}L_q$ is a partial L-function for $V$. Every other continuation
for $V$ agrees with this product on a punctured neighborhood of every point.
This is equality of meromorphic functions, allowing different assigned values
at isolated singularities. No nonzero weight is required to occur. In the
zero-space case the product is empty and gives $1$, as on p. 1175.
