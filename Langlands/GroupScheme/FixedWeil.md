# Equivariant points of a Weil restriction of a split torus

Ngô, *Le lemme fondamental pour les algèbres de Lie*, p. 33, Lemma 2.4.1
and the preceding construction, takes the diagonal fixed points in a Weil
restriction. Proposition 3.8.2 on p. 49 uses the same construction on the
normalized cameral cover. This module gives the common affine formulation
for a split torus and a constant group acting on the cover and the lattice.

## The action on points

Let $B$ be a commutative $R$-algebra, $X$ an abelian group and $W$ a group.
Use left actions $\rho$ by $R$-algebra endomorphisms of $B$ and $\tau$ by
integral linear automorphisms of $X$. The endomorphisms $\rho(w)$ are
invertible with inverse $\rho(w^{-1})$. On a commutative $R$-algebra $A$,
`unrestricted R B X` is the group of homomorphisms
$$
\chi:X\longrightarrow (B\otimes_R A)^\times.
$$
Here `Multiplicative X` writes the source multiplicatively. This is the
usual affine test for restriction of scalars of the diagonalizable group
with character group $X$. In a diagonal action, $w$ sends $\chi$ to
$(\rho(w)\otimes 1)\circ\chi\circ\tau(w)^{-1}$ on units. Thus `points ρ τ A`
is the subgroup cut out by the equations
$$
\chi(\tau(w)x)=(\rho(w)\otimes 1)\chi(x)
\qquad(w\in W,\ x\in X).
$$
The tensor product composition rule shows that `act` commutes with every
map $1\otimes f$ induced by a change of test algebra (`act_naturality`).
Restricting the coefficient maps therefore gives `pointFunctor ρ τ` and
the natural subgroup `inclusion ρ τ`.

## Representability statement

`RepresentationStatement` assumes that $B$ is finite projective over $R$,
that $X$ is finite free over $\mathbb Z$, and that $W$ is finite with
$|W|$ a unit in $R$. It asserts the existence of smooth affine commutative
group schemes $U,J$ over $\operatorname{Spec} R$ representing respectively
`unrestricted` and `pointFunctor` on affine tests, and a homomorphism
$J\to U$ which is a closed immersion. Under the two specified natural
isomorphisms its point map is exactly `inclusion` on every test algebra.

The finite projective hypothesis is the affine finite locally free condition
for restriction of scalars. The order hypothesis is the one used to average
infinitesimal lifts into the fixed locus. The statement isolates this
representability and smoothness assertion from the further identification
with a Néron model in Proposition 3.8.2.
