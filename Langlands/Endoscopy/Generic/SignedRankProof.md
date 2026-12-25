# Maximal rank at the signed shift

The theorem `signedRank` proves `SignedRankStatement`. Let $i : T \to M_{n+1}(E)$
be an injective $F$-linear map onto the signed skew matrices, those $v$ with
$S(v) = -v$ for the signed adjoint $S$ = `signedAdjoint σ (n+1)`, and let
$i(z)$ be the opposite unit shift $Z$. For $x \in T$ write
$d_x : T \to M_{n+1}(E)$, $d_x(w) = i(x)i(w) - i(w)i(x)$; its rank is
`signedOrbitDimension i x`. The theorem shows that the rank of $d_y$ is at most
the rank of $d_z$ for every $y \in T$.

Put $A = d_z$, $B = d_y$ and $D(t) = d_{z+ty} = A + tB$ for $t \in F$.

## Two lemmas

The lemma `extend` starts with a signed skew matrix $M$ commuting with $Z$. By
`SplitBC.Principal.commute_poly`, applied to the single nilpotent Jordan block
$Z$, the matrix $M$ is a polynomial $\sum_j a_j Z^j$ in $Z$. The family
$P(t) = \sum_j a_j (Z + tY)^j$ is continuous in $t$ and commutes with $Z + tY$.
By `signedTrace`, $S$ is an involutive anti-automorphism; since $Z + tY$ is
skew, $S$ preserves its centralizer. Hence $v(t) = \tfrac12 (P(t) - S(P(t)))$
is a continuous family of skew matrices commuting with $Z + tY$, and
$v(0) = M$.

The lemma `pencil` is linear algebra for a pencil $D(t) = A + tB$ of linear
maps $T \to V$. If $\dim \ker A \le \dim \ker D(t)$ for all $t$ near $0$, then
$\operatorname{rank} B \le \operatorname{rank} A$. Choose a linear section $s$
of $B$ onto its range $U$ and a linear projection $p : V \to U$ that is the
identity on $U$. Then $p D(t) s = p A s + t$. The endomorphism $-pAs$ of $U$
has finitely many eigenvalues, so arbitrarily near $0$ there is a $t$ that is
not one of them and at which the kernel bound holds. At such a $t$ the map
$D(t) s$ is injective on $U$, so $\operatorname{rank} B = \dim U \le
\operatorname{rank} D(t)$. Rank–nullity turns the kernel bound into
$\operatorname{rank} D(t) \le \operatorname{rank} A$.

## The proof

It remains to verify the hypothesis of `pencil`. Take a basis $b$ of
$\ker A$. Each $i(b_l)$ is skew and commutes with $Z$, so `extend` gives
continuous families $v_l(t)$ of skew matrices commuting with $Z + tY$, where
$Y = i(y)$, with $v_l(0) = i(b_l)$. The vectors $i(b_l)$ are linearly
independent because $i$ is injective, and linear independence is an open
condition, so the $v_l(t)$ stay independent for $t$ near $0$. Since the range
of $i$ is exactly the skew space, each $v_l(t)$ is $i(w_l)$ for some $w_l$, and
$w_l$ lies in $\ker D(t)$ because $v_l(t)$ commutes with $i(z + ty)$. These
$w_l$ are linearly independent, so $\dim \ker A \le \dim \ker D(t)$ near $0$,
and `pencil` gives the claim.
