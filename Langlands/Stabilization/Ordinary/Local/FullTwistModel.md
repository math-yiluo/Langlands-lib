# A common model for the maximal torus and the inner twist obstruction

In Arthur, *A stable trace formula III*, §7, proof of Lemma 7.2,
pp. 99–100, the places chosen for the inner forms must also realize
the prescribed torus. `FullTwistModelStatement` combines these two
requirements up to the vanishing of the character obstruction.

Let $E/F$ be a Galois extension of number fields. Fix a finite place
$v$ with a unique prolongation $w$, and write $k=F_v$, $W=E_w$. The
input consists of the following groups and local data.

* A connected reductive $F$-group $G$ has a prescribed maximal torus
  $j:T\to G_k$ split over $W$.
* A quasisplit connected reductive $k$-group $A$ has a maximal torus
  $D$ split over $W$. Take a separable closure $\Omega$ of $k$ containing
  $W$ and a class $x\in H^1(k,A)$ with locally constant representative.

In the application $G$ plays the role of the global quasisplit Levi and
$A$ that of the adjoint group of the local ambient quasisplit form. The
statement does not require a relation between the groups. It gives a
maximal torus $i:S\to G$ over $F$, the reductive invariant $a$ of $x$,
and an integer $n\ge3$ divisible by the order of $a$. There are number
fields $K/F$ and $L=KE$ with $L/K$ Galois of degree $[E:F]$ and
restriction isomorphism $b:\operatorname{Gal}(L/K)\simeq
\operatorname{Gal}(E/F)$. The torus $S_K$ is maximal in $G_K$, and
$S_L$ is split.

There are $n+1$ full places $Q_i$ of $L/K$ with distinct lower places
$t_i$. Each is a `FullCompletion.IsCopy` of $(v,w)$, so the lower and
upper completion maps are bijective. The inclusion $i$ at each $t_i$
is conjugate to $j$ after extending scalars from $k$ and applying the
canonical tower comparison, as expressed by `TorusConjugateAt`.
Each pair of upper completions admits an isomorphism preserving $E$
and satisfying `FullCompletion.Compatible`, including compatibility
with the decomposition maps.

Compose $b$ with extension to the unique completion to obtain
$q:\operatorname{Gal}(L/K)\simeq\operatorname{Gal}(W/k)$. On
$M=\pi_1(A)$ there is an action $\rho$ of $\operatorname{Gal}(L/K)$
such that the absolute action $\tau$ equals
$\rho\circ q^{-1}\circ\operatorname{res}_{W}$. For each of the first
$n$ places write $R_i$ for the pullback of $\rho$ along the decomposition
map and put $C_\sigma=\pi_0(\operatorname{Hom}(M,\mathbb C^\times)^\sigma)$.

`CancelsOnCopies` says the first $n$ lower places form a set of size
$n$ excluding the last. There are isomorphisms $e:C_\rho\to C_\tau$
and $r_i:C_\rho\to C_{R_i}$ induced by the identity on equal fixed
subgroups. There is a unique family of characters $\psi_i$ of $C_{R_i}$
satisfying
$$
\psi_i(r_i(e^{-1}[\kappa]))=\overline\kappa(a),\qquad
\prod_{i=0}^{n-1}\psi_i(r_i(c))=1
$$
for every $\tau$-fixed character $\kappa$ of $M$ and every $c\in C_\rho$.
Here $\overline\kappa$ is induced on coinvariants. Splitting $D$ over
$W$ gives the action through restriction, while local duality determines
the multiplicity to use in the torus construction. Realization of a
global inner form from the vanishing obstruction and the subsequent
transfer of the torus to that form are separate questions.
