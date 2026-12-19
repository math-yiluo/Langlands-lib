# Splitting a lattice condition along a parabolic decomposition

`LeviLatticeStatement` is the algebraic step in Waldspurger, *À propos du
lemme fondamental pondéré tordu*, §4.4, p. 146. There the condition
$Z+N\in\mathfrak k_{SC}$, with $Z=l^{-1}a^{-1}X_{SC}al$ in the Levi Lie
algebra and $N\in\mathfrak u_{Q_L}$, is split into $Z\in\mathfrak k_{SC}$ and
$N\in\mathfrak k_{SC}$. The text uses that the hyperspecial lattice is in
good position with respect to the Levi and the parabolic.

## Statement

Let $R$ be a ring, $\mathfrak g$ and $\mathfrak l$ modules over $R$,
$e:\mathfrak l\to\mathfrak g$ a linear map, and $\mathfrak n$,
$\bar{\mathfrak n}$ (`n`, `nBar`) submodules of $\mathfrak g$. Assume that

- the image $e(\mathfrak l)$ is disjoint from
  $\mathfrak n+\bar{\mathfrak n}$, and $\mathfrak n$ is disjoint from
  $\bar{\mathfrak n}$;
- the additive subgroup $\mathfrak k$ (`lat`) is in good position: every
  $y\in\mathfrak k$ is $a+b+c$ with $a\in\mathfrak k\cap e(\mathfrak l)$,
  $b\in\mathfrak k\cap\mathfrak n$ and $c\in\mathfrak k\cap\bar{\mathfrak n}$.

Then for every $z\in\mathfrak l$ and $N\in\mathfrak n$,
$$
 e(z)+N\in\mathfrak k \iff e(z)\in\mathfrak k \text{ and } N\in\mathfrak k .
$$

The disjointness hypotheses say that the sum
$e(\mathfrak l)+\mathfrak n+\bar{\mathfrak n}$ is direct. The statement
does not require the sum to be all of $\mathfrak g$, and it does not require
$e$ to be injective.

## Mathematical origin

Write $e(z)+N=a+b+c$ as in the good-position hypothesis. Then
$e(z)-a=(b-N)+c$ lies in $e(\mathfrak l)\cap(\mathfrak n+\bar{\mathfrak n})$,
so $e(z)=a$ and $(b-N)+c=0$. Since $b-N=-c$ lies in
$\mathfrak n\cap\bar{\mathfrak n}$, also $N=b$. The converse holds because
$\mathfrak k$ is closed under addition.

In the intended application, $\mathfrak g$ is the Lie algebra of $G_{SC}$
over $F$, $e$ the inclusion of the Lie algebra of the Levi $L_{sc}$,
$\mathfrak n=\mathfrak u_{Q_L}$, $\bar{\mathfrak n}$ the nilpotent radical
of the opposite parabolic and $\mathfrak k=\mathfrak k_{SC}$. Good position
of the hyperspecial lattice is a hypothesis here. This statement does not
establish it for the groups of the text.
