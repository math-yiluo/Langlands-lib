# The inner twist obstruction at a set of full places

Arthur, *A stable trace formula III*, §7, proof of Lemma 7.2, p. 100,
chooses a proper subset $U$ of the available places so that the sum of
the transported local invariants maps to zero. `FullTwistProductStatement`
gives this calculation in multiplicative character notation. It applies
to the adjoint group of the quasisplit form in that argument.

Let $G$ be quasisplit connected reductive over a nonarchimedean local
field $k$ with separable closure $\Omega$. Write $\tau$ for the action
of $\Gamma_k$ on $M=\pi_1(G)$. For any action $\sigma$ on $M$ write
$$
D_\sigma=\operatorname{Hom}(M,\mathbb C^\times)^\sigma,\qquad
C_\sigma=\pi_0(D_\sigma).
$$
Given a locally constant cohomology class $x\in H^1(k,G)$, there is a
reductive invariant $a\in(M_{\Gamma_k})_{\rm tors}$ of $x$ in the sense
of `HasReductiveInvariant`, and there is an integer $n\ge 3$ divisible
by the order of $a$, with the following property.

Take any Galois extension $E/F$ of number fields and any action $\rho$
of $\operatorname{Gal}(E/F)$ on $M$ through which $\tau$ factors by a
specified surjection $s:\Gamma_k\to\operatorname{Gal}(E/F)$. Suppose
$n+1$ full places are given with distinct lower places. Thus each
finite place $v_i$ has a unique prolongation $w_i$ to $E$. The first
$n$ lower places form a set of size $n$ excluding the last one. For each
of those $n$ places, `FullCompletion.localRep` is the action $R_i$ of
$\operatorname{Gal}(E_{w_i}/F_{v_i})$ obtained from $\rho$ by the
decomposition map.

There are isomorphisms $e:C_\rho\to C_\tau$ and $r_i:C_\rho\to C_{R_i}$
satisfying `IsComponentComparison`. This means the corresponding fixed
subgroups agree and the maps preserve representatives. There is a unique
family of characters $\psi_i$ of $C_{R_i}$ satisfying both
$$
\psi_i(r_i(e^{-1}[\kappa]))=\overline\kappa(a)
\quad(\kappa\in D_\tau),\qquad
\prod_{i=0}^{n-1}\psi_i(r_i(c))=1\quad(c\in C_\rho),
$$
where $\overline\kappa$ denotes the character on coinvariants. Fullness
makes the decomposition maps surjective, so comparison preserves the
whole fixed dual centre. The product then consists of equal factors and
the divisibility condition kills it by local duality.

The assertion chooses $n$ before the global model. It deals with the
character obstruction for the given actions. It assumes the factorization
and the supply of places, and makes no assertion about global realization
of the inner twist.
