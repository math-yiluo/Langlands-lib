# Orders annihilating the two character cokernels

The theorem `isogenyDenominator` in this module proves
[`IsogenyDenominatorStatement`](IsogenyDenominator.md) at its universe
levels `i, x, y, u, v`. See the statement page for the lattice conventions
and the applications to Waldspurger's isogenies. The module also proves
`fixedPull_injective` and `centralPull_injective`, which say that the two
restriction maps of characters are injective.

The statement has two clauses for a prime $p$. For a finite group $\Gamma$
acting faithfully on a free lattice $Y$ of finite rank with
$\operatorname{rank} Y+1<p$, the order $n=|\Gamma|$ is prime to $p$ and
$n\chi$ lies in the image of `fixedPull` for every $\chi$ on the fixed
sublattice. For a based root datum with $\operatorname{rank} Y+1<p$, the
order $n$ of the Weyl group of the flipped datum is prime to $p$ and $n\chi$
lies in the image of `centralPull` for every pair $\chi$ of characters of
the central lattice $Z$ and the coroot lattice $R$. The proof of each clause
combines a prime bound (`order_prime_to`) with an integral lift
(`fixed_lift`, `central_lift`). The only Library result used besides the
statement module is `Langlands.Ngo.finite_weylGroup` (in
`Langlands.Ngo.GoodCharacteristicProof`): the Weyl group of a root pairing
with finitely many roots is finite.

## The prime bound

The private lemmas `end_eq_one_rat`, `end_eq_one_int` and `weyl_sub_mem`
repeat private lemmas of the same names in
`Langlands.Ngo.GoodCharacteristicProof`, which cannot be imported.

`end_eq_one_rat`: if $f$ is an endomorphism of a rational vector space of
dimension less than $p-1$ with $f^p=1$, then $f=1$. The irreducible
polynomial $\Phi_p$ has degree $p-1$, larger than that of
$\operatorname{charpoly}(f)$, so the two are coprime. Bézout and
Cayley–Hamilton give a left inverse to $\Phi_p(f)$. Since
$\Phi_p(f)(f-1)=f^p-1=0$, we have $f=1$. `end_eq_one_int` deduces the same
for a free lattice of finite rank, because scalar extension to $\mathbb Q$
is injective on endomorphisms and preserves the rank.

`order_prime_to`: suppose that a finite group acts faithfully on a free
integral lattice with $\operatorname{rank}+1<p$. If $p$ divided the group
order, Cauchy's theorem would give an element $g$ of order $p$. Its action
satisfies $\rho(g)^p=1$, hence $\rho(g)=1$ by `end_eq_one_int`, hence $g=1$
by faithfulness, contradicting the order of $g$.

## Two integral lifts

For a finite group $\Gamma$ put $n=|\Gamma|$ and $N=\sum_{g\in\Gamma}g$.
The norm $N$ lands in the fixed sublattice and is unchanged by precomposition
with any $g$; on the fixed sublattice it is multiplication by $n$
(`norm_fixed`). Thus if $a$ is a character on the fixed sublattice,
$a\circ N$ is a fixed character on the original lattice. Its restriction is
$n a$ (`fixed_lift`).

For the second clause let $P$ be the flipped datum, whose weights are the
cocharacters. The Weyl group of $P$ is finite by
`Langlands.Ngo.finite_weylGroup`. Its action on cocharacters is faithful
(`weyl_faithful`), since an automorphism of a root pairing is determined by
its map on weights (`RootPairing.Equiv.weightHom_injective`), so
`order_prime_to` gives the prime bound. The reflection formula and induction
on the Weyl group show that the invariants are the common root kernel $Z$
(`weyl_fixed_iff`) and that each $w y-y$ lies in the integral coroot span
$R$ (`weyl_sub_mem`). Hence $N$ takes values in $Z$ (`norm_mem_central`)
and $n\,\mathrm{id}-N$ takes values in $R$ (`sub_norm_mem_coroot`).
Moreover $N$ vanishes on $R$ (`norm_kills_span`). Indeed, $R$ is stable
under the Weyl group by the displacement formula, so $N(R)\subseteq R$, and
the invariant vector $N(r)$ is killed by every coroot of $P$ (the roots of
the original datum) and so lies in the kernel of the root form of $P$. That kernel is disjoint from $R$
(`RootPairing.disjoint_rootSpan_ker_rootForm`).

For $a\in Z^\vee$, $b\in R^\vee$, perfect duality produces a character
whose value at $y$ is
$$
a(Ny)+b(ny-Ny).
$$
Its restrictions to $Z$ and $R$ are $n a$ and $n b$ (`central_lift`). Both
lifts are integral, so they give the required annihilators even without the
prime bound.

## Injectivity on characters

`fixedPull_injective` evaluates an invariant character on $Ny$ to recover
$n$ times its value on $y$. For `centralPull_injective` evaluate the two
restrictions on $Ny$ and $ny-Ny$ and add. In both cases multiplication
by $n>0$ is injective in $\mathbb Z$, and for `centralPull_injective`
perfect duality then identifies the character.
