# A compact open cutoff from the block profile

`Frame.cutoff` constructs a weight on a topological group $\Gamma$ for a fixed closed subgroup $T$ with Haar measure $\mu$. The idea is to choose one translated profile on each orbit of profiles over a height ball. Translating far enough in a single direction makes this choice stable under a fixed open subgroup. The profile and its stability estimates are developed in `TorusBlockProfile`.

Let $h$ be nonnegative, zero at the identity, symmetric under inversion and subadditive under multiplication (`Length`), with compact sublevel sets. Use a frame over an ultrametric normed field with constant $C>0$ and logarithmic weights $\lambda_i$. Suppose $K$ is an open subgroup of height zero whose elements act by small linear maps.

## Choosing a direction and a profile

`Frame.separating` chooses $s\in T$ such that for every pair of weights either they agree on all of $T$ or their values at $s$ differ by more than $10$ in absolute value. Induct over the finite set of pairs. For a new unequal pair choose $u$ distinguishing it and replace the previous element by $u^n s$. For each pair the difference is affine in $n$. A zero slope preserves the old difference, and a nonzero slope eventually makes the absolute value greater than $10$. A single large $n$ works for the finitely many pairs.

Take $d=\lambda(s)$ as order parameter. Then the profile $p$ satisfies $p(tg)=\lambda(t)+p(g)$. For $R\ge1$ put

$$
B=R+C,\qquad a=s^{\lceil B\rceil}.
$$

For $h(g)\le R$, `pick` chooses an element $f$ of height at most $R$ such that $p(f)\in p(g)+\lambda(T)$. The element $g$ witnesses existence. Choice is applied to this predicate on $f$, so equal profile orbits give the same choice (`pick_mul`). Write $f_g$ for the result. A point $z$ is `Selected` if it can be written $tg$ with $t\in T$, $h(g)\le R$ and

$$
p(z)=\lambda(a)+p(f_g).
$$

## Stability and the height estimate

Both $p(g)$ and $p(f_g)$ have coordinates bounded in absolute value by $B$. Hence for selected $tg$,

$$
|\lambda_i(t)-\lambda_i(a)|\le 2B.
$$

Each positive gap for $s$ exceeds $10$, so the corresponding gap for $t$ exceeds $4B$ even after the errors in both coordinates. This also covers a single block, for which there are no gap inequalities. By `profile_small`, $p(kz)=p(z)$ for $k\in K$. The frame bounds $h(a^{-1}t)$ by $2B+C$. Using $h(a)\le\lceil B\rceil h(s)$, subadditivity and $R\ge1$, `selected_bounds` gives

$$
h(z)\le DR,\qquad D=(2+C)h(s)+3+3C.
$$

The same bound holds on the set $P_R$ of all $kz$ with $k\in K$ and $z$ selected. This set, called `patch`, and its complement are unions of open cosets $Kz$. Thus $P_R$ is clopen and compact by the height bound. The choice of $f_g$ needs no regularity.

## Exactly one coset on every required fibre

Let $H=\ker\lambda$, called `units`. For $h(g)\le R$ choose $u$ with $p(f_g)=\lambda(u)+p(g)$. Then `patch_fibre` shows

$$
tg\in P_R\quad\Longleftrightarrow\quad (au)^{-1}t\in H.
$$

Indeed the right side is precisely the selected profile equation at $tg$, so it suffices to take $k=1$. Conversely, if $tg=kz$ with $z$ selected, then $p(tg)=p(z)$. Even if $z$ was selected using a different bounded point, the two bounded points have the same profile orbit and hence the same choice. This gives the equation at $tg$.

The subgroup $H$ contains $T\cap K$ because small maps preserve the norm and so do their inverses. Testing on coordinate vectors gives zero logarithmic weights. Thus $H$ is open and closed in $T$. Its height is at most $C$, so it is compact since $T$ is closed and the height balls are compact. In particular $0<\mu(H)<\infty$.

Take $w_R=\mathbf 1_{P_R}/\mu(H)$ with complex values. The left invariance of Haar measure gives integral one on every required fibre by the coset formula. This weight is continuous, compactly supported and left $K$-invariant. Taking $c=\max(1,1/\mu(H),D)$ bounds both its norm and the height of its nonzero locus by $cR$.
