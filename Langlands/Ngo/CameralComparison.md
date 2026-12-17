# Comparing the regular centralizer with the cameral torus

Ngô, *Le lemme fondamental pour les algèbres de Lie*, Proposition 2.4.2
(pp. 33–35), constructs a canonical homomorphism $j:J\to J^1$ which
is an isomorphism over $\mathfrak c^{rs}$. `CameralComparisonStatement`
states the split version in good characteristic on affine tests. The group
action represents the adjoint action, the characteristic map is given by
Chevalley restriction and the section identifies the quotient with the
Kostant slice. Here $J$ is the stabilizer of that section and $J^1$ is
`Cameral.fixed`, the Weyl fixed group of the Weil restriction.

The statement specifies canonicity by uniqueness with a prescribed
restriction. Write $B=k[\mathfrak t]$ and $R=B^W$. A lift $x:B\to A$
gives the test `Cameral.testAt` by restriction to $R$.
`Cameral.evaluation_tmul` computes the corresponding evaluation on the
cover as $b\otimes a\mapsto x(b)a$.

Suppose the discriminant at $x$ is a unit. Let $g$ carry the toral
vector of $x$ to $\epsilon(\pi x)$ by the adjoint action.
`Cameral.IsComparison` requires each point $a$ of $J$ over $\pi x$ to
have image $gtg^{-1}$ in $G(A)$ for some $t\in T(A)$ such that every
character of $j(a)$ evaluates along $x$ to that character of $t$.
This spells out the regular semisimple identification in Ngô's proof
using the given pinning and the inclusion of the stabilizer in $G$.
It is imposed for every such lift and conjugating element, with no
global choice of either.

`Cameral.IsRegularIso` tests invertibility after restriction to the
category of algebras over any $R$-algebra inverting the discriminant.
`Cameral.isRegularIso_of_factor` proves this conclusion whenever the map
factors through an isomorphism to the subfunctor $J'$ defined by the
root conditions.
It composes the restricted isomorphism with `Cameral.isIso_inclusion`.
This file does not prove existence or uniqueness of the comparison.
