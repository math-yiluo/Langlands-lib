# The full twisted centralizer of a common regular point

This module proves `LeviCentralizerStatement` from
[OrbitWeights](OrbitWeights.md) as the theorem `leviCentralizer`.

## Statement

Let $F$ be a nonarchimedean local field of characteristic zero, $G$ and $M$
affine group schemes over $F$ locally of finite type, $\alpha$ and $\beta$
automorphisms of $G$ and $M$, and `L : LeviCoordinates α β` the data of a
twisted Levi of $(G,\alpha)$ described in [LeviCoordinates](LeviCoordinates.md).
Write $i:M(F)\to G(F)$ for the inclusion of rational Levi points and
$j(y)=i(y)z$ for the chart of twisted spaces. Let $p\in M(F)$ be strongly
regular both for $\beta$ in the Levi and, through $j$, for $\alpha$ in the
ambient group (`L.regular`). The twisted centralizer of $y$ for $\alpha$ is
$Z_\alpha(y)=\{g\in G(F) : g\,y\,\alpha(g)^{-1}=y\}$ (`rationalTwist α`,
`TwistedSpace.centralizer`). Then

$$
 i\bigl(Z_\beta(p)\bigr)=Z_\alpha\bigl(j(p)\bigr).
$$

The centralizers are the full ones, not their neutral components.

## Source

The inclusion $Z_\alpha(j(p))\subset i(M(F))$ follows Mœglin–Waldspurger,
*Stabilisation de la formule des traces tordue*, vol. 1, I.3.1(9)–(10),
pp. 55–56 (`moeglin-waldspurger-2016-twisted-stabilization-1`, PDF SHA-256
`2caeb9f86b89c55698bddaae60350c5dc69407bf9b694284302d0dbc90206f9d`). There a
twisted Levi space $\widetilde M$ equals the centralizer of its split
central torus $A_{\widetilde M}$, by summing a cocharacter defining the
parabolic over its orbit under $\theta$. For a strongly regular $\gamma$ the
centralizer $Z_G(\gamma)$ is commutative and contains $A_{\widetilde M}$,
so it centralizes $A_{\widetilde M}$ and lies in $M$. The statement is
used for the coefficient $[Z_G(\gamma;F):G_\gamma(F)]^{-1}$ of I.2.4 p. 35
when passing from $\widetilde M$ to $\widetilde G$.

## Proof

The Lean proof is `LeviCoordinates.centralizer_map_eq`. It works with one
cocharacter $\psi$ of the split central torus in place of the whole torus.

**Image of the Levi centralizer.** `LeviCoordinates.j_conj` says that $j$
intertwines twisted conjugation: $j(m\,y\,\beta(m)^{-1}) =
i(m)\,j(y)\,\alpha(i(m))^{-1}$. It follows from the chart identities
`L.chart.left` and `L.chart.right`. Hence $i(Z_\beta(p))\subset Z_\alpha(j(p))$.

**An invariant central cocharacter.** `LeviCoordinates.exists_invariantCocharacter`
gives $\psi:\mathbb G_m\to M$, central in $M$, fixed by $\beta$, such that the
dynamic parabolic of $\psi$ composed into $G$ is the parabolic $P$ of `L`.
The construction follows the averaging argument of I.3.1(10):

1. `parabolicDynamic` gives a cocharacter $\chi$ of $G$ with $P=P(\chi)$, and
   `IsRationalLeviSubgroup.exists_centralCocharacter_of_dynamicParabolic` replaces
   it by a central cocharacter $\psi_0$ of $M$ with the same parabolic.
2. `splitComponentStatement` gives a split torus $A$ in the center of $M$
   through which every central cocharacter factors. Write
   $\beta^n\psi_0=\nu_n$ with $\nu_n$ in the cocharacter lattice of $A$.
3. `LeviCentralizerProof.periodic`: since $\beta$ has finite geometric outer
   order (`L.leviOrder`), some power $\beta^k$ with $k>0$ is inner after base
   change to an algebraic closure. Inner automorphisms fix central
   cocharacters and base change is faithful, so $\beta^k\psi_0=\psi_0$, hence
   $\nu_k=\nu_0$.
4. Put $\psi=\sum_{n<k}\nu_n$. `LeviCentralizerProof.sum_shift` moves the sum
   by $\beta$, and $\nu_k=\nu_0$ gives $\beta\psi=\psi$.
5. Each $\beta^n\psi_0$ defines $P$. The ambient automorphism
   $\operatorname{Int}(z)\circ\alpha$ restricts to $\beta$ on $M$ (`L.twist`)
   and preserves the unipotent radical (`L.square` at $y=1$). So
   `LeviCentralizerProof.mapsRange` shows that it preserves $P=MU$, and
   `LeviCentralizerProof.sameParabolic` that it carries a cocharacter
   defining $P$ to another one.
6. `LeviCentralizerProof.sum_parabolic`: cocharacters of a split torus with a
   common dynamic parabolic give that parabolic for their sum. This uses
   the sign criterion `RelativeRoot.parabolic_le_iff_nonnegative_rootSupport`:
   a root is nonnegative on the sum exactly when it is nonnegative on each
   term.

**The centralizer of $\psi$ is the Levi.** `LeviCoordinates.leviRepresents`
applies `IsRationalLeviSubgroup.centralizer_eq_of_dynamicParabolic`: the
dynamic centralizer of a cocharacter of $M$ defining $P$ is represented by
$M\to G$. `LeviCoordinates.leviClosed` shows that $M$ is a closed subgroup
of $G$.

**Ambient centralizer into the Levi.** Let $x\in Z_\alpha(j(p))$.

1. A `RegularModel` $R$ for $j(p)$ gives a commutative group scheme $R.Z$
   representing the fixed subgroup of the automorphism
   $\operatorname{Int}(j(p))\circ\alpha$. `schemeCentralizer` identifies its
   rational points with $Z_\alpha(j(p))$, so $x$ is the image of a rational
   point $a$ of $R.Z$.
2. `LeviCoordinates.leviSquare` says that the automorphism at $j(y)$
   restricts on $M$ to the automorphism $\operatorname{Int}(y)\circ\beta$ at
   $y$. As $\psi$ is fixed by $\beta$ and central, it is fixed by
   $\operatorname{Int}(p)\circ\beta$. So its image in $G$ is fixed by the
   automorphism at $j(p)$ and lifts through $R.Z$
   (`IsRepresentedBy.liftOfLE`).
3. $R.Z$ is commutative, so $x$ commutes with the image of $\psi$. By
   `torusCentralizer_gm_eq_dynamicCentralizer`, $x$ lies in the dynamic
   centralizer of $\psi$, which is $M$. So $x=i(m)$ for some $m\in M(F)$.
4. By `j_conj`, $j(m\,p\,\beta(m)^{-1})=x\,j(p)\,\alpha(x)^{-1}=j(p)$, and
   $j$ is injective (`LeviCoordinates.j_injective`, from $j(y)=i(y)z$ and the
   injectivity of $i$). So $m\in Z_\beta(p)$.

## Helper lemmas

The lemmas of the namespace `LeviCentralizerProof` and the lemmas
`exists_invariantCocharacter`, `leviSquare`, `leviClosed` and
`leviRepresents` of `LeviCoordinates` restate, as public declarations,
private lemmas of the module
`Langlands.Endoscopy.SimultaneousTransfer.LeviSeparation` (`inv_square`,
`mapsRange`, `sameParabolic`, `periodic`, `sum_shift`, `sum_parabolic`,
`invariantCocharacter`, `leviSquare`, `leviClosed` and `leviRepresents`).
Private declarations cannot be used from another module.
