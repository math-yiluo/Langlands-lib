# Fixed dual centres under a change of coroot subsystem

`dualTorusPlacementStatement` proves
[`DualTorusPlacementStatement D Γ`](DualTorusPlacement.md) for every based
datum `D` and every group `Γ`. This is the inclusion of fixed centres in the
upper diagram of J.-L. Waldspurger, *À propos du lemme fondamental pondéré
tordu*, §6.3, pp. 160–161, written on the common maximal torus as in the
[statement page](DualTorusPlacement.md). The argument is direct and uses only
the definitions of `dualCentre`, `dualAction` and
`LocalDuality.pinnedFixedCentre`.

## Notation

Let $A,B$ be `TorusPlacedDual D Γ`, with cocharacter lattices $Y_A,Y_B$ and
placements $q_A:Y_D\to Y_A$, $q_B:Y_D\to Y_B$ (`placement.characters`). For
$\gamma\in\Gamma$ write $c_A(\gamma)$ and $c_B(\gamma)$ for the coweight
equivalences of the pinned automorphisms `A.action γ` and `B.action γ`. A
point of the dual torus of $A$ is a homomorphism
$\lambda:Y_A\to\mathbb C^\times$ (written multiplicatively in Lean), and
`dualAction` acts by $\lambda\mapsto\lambda\circ c_A(\gamma)$
(`dualAction_apply`).

The hypothesis `A.CorootSubsystem B` supplies an additive isomorphism
$u:Y_B\to Y_A$ with

1. $u\circ q_B=q_A$;
2. $u(\check\beta)$ is a coroot of $A$ for every coroot $\check\beta$ of $B$;
3. $u(c_B(\gamma)^{-1}y)-c_A(\gamma)^{-1}u(y)$ lies in the integral coroot
   lattice $R_A=\langle\check\alpha_A\rangle_{\mathbf Z}$ (`corootSpan ℤ`)
   for all $\gamma$ and $y\in Y_B$.

## Two lemmas on the coroot annihilator

`dualCentre_corootSpan`: a point $\lambda$ of `dualCentre` is $1$ on every
coroot, hence on all of $R_A$. The Lean proof is induction over
`Submodule.span_induction`: the generators are coroots, and the property is
preserved by $0$, sums and integer multiples because $\lambda$ is a
homomorphism.

`dualCentre_eq_of_sub_mem`: consequently, such a $\lambda$ takes equal values
at $y$ and $z$ whenever $y-z\in R_A$, since
$\lambda(y)\lambda(z)^{-1}=\lambda(y-z)=1$.

## The proof

Let $\kappa\in$ `A.fixed`. By definition of the image subgroup,
$\kappa=\lambda\circ q_A$ for some $\lambda$ in
`LocalDuality.pinnedFixedCentre A.datum A.action`. So $\lambda$ is trivial on
the coroots of $A$ and $\lambda\circ c_A(\gamma)=\lambda$ for every $\gamma$.
Evaluating the second equation at $c_A(\gamma)^{-1}z$ gives
$\lambda(c_A(\gamma)^{-1}z)=\lambda(z)$ for all $z\in Y_A$ (the local fact
`hinv`).

Put $\mu=\lambda\circ u$, a point of the dual torus of $B$. Three checks
show that $\kappa$ is the image of $\mu$ in `B.fixed`.

- **$\mu$ is central.** For a coroot $\check\beta$ of $B$, condition 2 writes
  $u(\check\beta)=\check\alpha$ for a coroot $\check\alpha$ of $A$, and
  $\lambda(\check\alpha)=1$.
- **$\mu$ is fixed.** Fix $\gamma$ and $y\in Y_B$. Condition 3 applied to
  $c_B(\gamma)y$ says that $u(y)-c_A(\gamma)^{-1}u(c_B(\gamma)y)\in R_A$.
  By `dualCentre_eq_of_sub_mem` and then `hinv`,
  $$
  \lambda(u(y))=\lambda\bigl(c_A(\gamma)^{-1}u(c_B(\gamma)y)\bigr)
  =\lambda\bigl(u(c_B(\gamma)y)\bigr),
  $$
  which is the equation $\mu\circ c_B(\gamma)=\mu$ at $y$.
- **$\mu$ places to $\kappa$.** By condition 1,
  $\mu\circ q_B=\lambda\circ u\circ q_B=\lambda\circ q_A=\kappa$.

Equalities of points of the dual torus are proved pointwise with
`MonoidHom.ext`. The theorem uses only the standard axioms `propext`,
`Classical.choice` and `Quot.sound`.
