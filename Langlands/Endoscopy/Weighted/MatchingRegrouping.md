# Regrouping the transferred regular sum over a descent family

`Langlands.Endoscopy.Weighted.MatchingRegroupingStatement` states formula
(2) of W4 §5.4, p. 153, as a finite-sum identity. It rewrites the sum
`Langlands.Endoscopy.Weighted.transferredRegularSum` over representatives of
the matching $M$-conjugacy classes as a sum over the members of a descent
family (`Langlands.Endoscopy.Weighted.DescentFamily`) whose component is
surviving, with the weights given by the fibre count of
`Langlands.Endoscopy.Weighted.MatchingFibreStatement`.

## The data

Let $G$ act on a twisted space through `B : TwistedSpace G X`, let
$M\le G$ and let `locus` be a set of elements of $\tilde G$.

- On the class side, $R$ is a finite type and $\delta:R\to\tilde G$ satisfies
  `MatchingRepresentatives B M locus δ`: one representative of each
  $M$-conjugacy class meeting `locus`. With subgroups `connected r` and
  values $\Delta_r$, $J_r$, the transferred regular sum is
  $$
  \sum_{r\in R}\frac{\Delta_r J_r}{[Z_G(\delta_r):\mathrm{connected}(r)]}.
  $$
- On the parameter side, $\Xi$ is a finite type and
  `DescentFamily B M index ϕ I N` holds, with components $i\in Y$, subgroups
  $N_i\le I_i\le M$ and `connectedFamily q` $=Z_G(\phi(q))\cap N_i$ for
  the component $i$ of $q$. `surviving` is a decidable predicate on
  components, $c$ is `Nat.card {j // surviving j}`, and $[I_i:N_i]=c$ for
  every surviving component $i$ (the hypotheses of the second identity of
  `MatchingFibreStatement`).

The remaining hypotheses connect the two sides. For every $q$ with a
surviving component:

- $[Z_M(\phi(q)):\mathrm{connectedFamily}(q)]\ne 0$, where
  $Z_M(\phi(q))=Z_G(\phi(q))\cap M$; this index is finite;
- $\phi(q)$ lies in `locus`;
- $T_q=\Delta_r J_r/[Z_G(\delta_r):\mathrm{connected}(r)]$ for every
  $r$ with $\delta_r$ $M$-conjugate to $\phi(q)$, that is, $T_q$ is the
  summand of the class side at the representative of the class of $\phi(q)$.

Finally $\Delta_r J_r=0$ for every $r$ such that $\delta_r$ is
$M$-conjugate to no $\phi(q)$ with a surviving component.

## The statement

Under these hypotheses,
$$
\sum_{r\in R}\frac{\Delta_r J_r}{[Z_G(\delta_r):\mathrm{connected}(r)]}
=\sum_{\substack{q\in\Xi\\ \mathrm{index}(q)\ \text{surviving}}}
\frac{[Z_M(\phi(q)):\mathrm{connectedFamily}(q)]}{c}\,T_q .
$$
Indices are `Subgroup.relIndex` and are cast to $\mathbb C$; the sum on the
right runs over `Finset.univ.filter (fun q => surviving (index q))`.

The identity is a regrouping of the right side by $M$-conjugacy classes. By
the second identity of `MatchingFibreStatement`, the number of $q'$ with a
surviving component and $\phi(q')$ $M$-conjugate to $\phi(q)$ is
$c\,[Z_M(\phi(q)):\mathrm{connectedFamily}(q)]^{-1}$, so the weights of the
members in one class add up to $1$. Classes met by no such member contribute
$0$ on the left by the vanishing hypothesis.

## Source and application

The source is J.-L. Waldspurger, *À propos du lemme fondamental pondéré
tordu*, Math. Ann. 343 (2009), `waldspurger-2009-twisted-weighted-fl`,
SHA-256 `dd496bd6ad951eae5585496abe3d46ecff353f4ba1888c4400ac5ad39cc9a647`,
§5.4, pp. 152–153. There $\Xi$ is the set of pairs $(y,X)$ with
$y\in\dot Y_\eta$ and $X\in\Xi[y]$,
$\phi(y,X)=\exp(\bar\psi[y]^{-1}(X^*_Z+X))\,y\eta y^{-1}$, the surviving
components are the $y\in\dot Y_\eta^{\tilde K_M}$ and $c$ is their number.
W4 first notes that the term of a class vanishes unless its $G(F)$-class
meets $\tilde K$, and then, by §5.4 (1), unless its $M(F)$-class meets
$\tilde K_M$; this is the vanishing hypothesis. Formula (2) reads
$$
r^{\tilde G,\omega}_{M'}(\gamma)=
\sum_{(y,X)\in\Xi^{\tilde K_M}}
c^{-1}[Z_M(\phi(y,X))(F):M_{\phi(y,X)}(F)]\,
\Delta(\gamma,\phi(y,X))\,r^{\tilde G,\omega}_{\tilde M,\tilde K}(\phi(y,X)),
$$
which is the right side above with $T_{(y,X)}$ the term of
$r^{\tilde G,\omega}_{M'}(\gamma)$ at the class of $\phi(y,X)$ and
`connectedFamily` $(y,X)=M_{\phi(y,X)}(F)$.
