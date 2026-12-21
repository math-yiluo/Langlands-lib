# Modified root coefficients

Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*,
vol. 1, II.1.4, printed pp. 191–193, defines a vector for **every**
root of the connected centre of the Levi subgroup over a splitting
field. The construction uses the pole coefficient of Arthur, *The local
behaviour of weighted orbital integrals*, §3, pp. 236–238, in a group
that depends on the root.

## Reduction to a group for one root

In `multipleGroup` take `G` and `M` to be the geometric point groups,
`roots` the finite set $\Sigma(Z(M)^0)$ in its real Euclidean model,
and `U γ` the root subgroup for $\gamma$. The subgroup

$$
G_\beta=\langle M,U_\gamma :
     \gamma\in\Sigma(Z(M)^0)\cap\mathbb Z\beta\rangle
$$

uses integer multiples, including negative ones. In particular if a
proper fraction of $\beta$ is also a root, its subgroup is not included
among the generators on account of that fraction. The opposite radical
`oppositeRootGroup` uses just the negative integer multiples. In $G_\beta$
the root $\beta$ is indivisible.

`RankOneTest` supplies the choices of cocharacter, representation,
extremal vector, weight and coroot for the pole calculation described
in `ArthurRho`. The representation space can vary with the root.
The positive pairing is required explicitly. Use a transverse
cocharacter, the algebraic representation and extremal vector for
the given weight, and the coroot of $\beta$ in $G_\beta$. With these
choices, `rankOneLeading` evaluates `rhoArt` in $G_\beta$ on the
image of $u\in M$ and forms

$$
c(\beta)=\rho^{\mathrm{Art},G_\beta}(\beta,u)\check\beta .
$$

## Finite recursion and descent

The split recursion on pp. 191–192 first passes from $G$ to $G_\beta$
if necessary and then subtracts the contributions at $n\beta$ for
$n>1$. For each such root the same reduction inside $G_\beta$ selects
$G_{n\beta}$, since the integral multiples of $n\beta$ are integral
multiples of $\beta$. This gives the equivalent finite recursion

$$
\rho(\beta)=c(\beta)-
    \sum_{\gamma\in\operatorname{higherMultiples}(\Sigma,\beta)}
       \rho(\gamma).
$$

`splitRhoAux` iterates this rule starting at zero and extends by zero
off the root set. `splitRho` uses $|\Sigma|$ iterations. A chain of
successive larger multiples has strictly increasing norms for nonzero
roots, so it visits at most $|\Sigma|$ roots. `modifiedRhoSplit` uses
the leading vectors computed above. The indexing set counts each
multiple once since $\beta\ne 0$.

For `modifiedRho` take `a` to represent $\mathcal A_M$ inside the
split space, with compatible inner product so that restriction is
orthogonal projection. Formula II.1.4(1) on p. 192 becomes

$$
\rho^G(\alpha,u)=
\sum_{\beta|_{A_M}=\alpha}\operatorname{pr}_{\mathcal A_M}\rho(\beta).
$$

This sum is interpreted on nonzero relative roots. It precedes the
further projection for a Jordan centralizer in II.1.5. The definitions
operate on the indicated groups and root data. They do not certify that
a given system of subgroups and representation choices arises from
a reductive group or establish independence of these choices.
