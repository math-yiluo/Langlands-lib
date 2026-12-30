# Cartan truncation for a regular semisimple Lie algebra orbit

`cartanTruncation` proves `CartanTruncationStatement`. It applies
`CartanTruncation.counting` to the adjoint action on the rational Lie
algebra. Write $x$ for the given regular semisimple point and $T$ for its
stabilizer, equipped with the given Haar measure $dt$.

## Compactness near the orbit

The compactness lemma `CartanCompact.compactnessLemma` provides a neighborhood
of $x$ in which one can let the source vary in its Cartan subalgebra.
For a compact target, the conjugators then lie in a fixed compact set times
$T$. By `RegularLocal.eventually_conj_cartan`, each $y$ sufficiently near
$x$ in the full Lie algebra can be written $y=u v$ for $v$ in that Cartan
neighborhood. Here $uv$ denotes the adjoint action. Choose an open
neighborhood $V$ of such $y$ inside a fixed compact neighborhood $L$.

If $g^{-1}y$ is in a second compact set $B'$, apply the compactness lemma
twice, to $u$ with target $L$ and to $g^{-1}u$ with target $B'$. This gives
$u=p t$ and $g^{-1}u=q s$ for $t,s\in T$ and $p,q$ in fixed compact sets
$P,Q$. Thus $g=p(ts^{-1})q^{-1}$ belongs to $CTC$ with $C=P\cup Q^{-1}$.
This is `compactness_near`. Fix a compact neighborhood $U$ of $x$ in $V$
before choosing the scale and target.

## Application of the count

Choose a closed matrix representation of positive dimension by
`Plancherel.exists_isClosedSubgroup_fin_succ`. Its `rationalHeight` is
continuous, subadditive, symmetric under inversion and zero at the identity.
Its sublevel sets are compact. They are open as well since the height is
invariant under left multiplication by the open `rationalHeightSubgroup`.
The stabilizer is closed by continuity of the action, and
`torusHeightBallVolume` gives the polynomial sublevel volume bound for $dt$.

Choose a maximal split torus and a generic cocharacter. The module
`CartanParameters` gives the compact cover by $R A(y) R$ for uniformizer
powers $A(y)$, a compact open subgroup $K$ separating these parameters by
double cosets, and diagonal coordinates for the inverse adjoint action.
For $a\ne 0$ and compact $B$ let

$$
X_n=\{g:\exists v\in U,\ a^n g^{-1}v\in B\}.
$$

The lemma `parameters` applies `CartanTruncation.replacement` in these
coordinates using the compactness just established. It gives a fixed weight
cutoff coefficient and a compact set $W$ satisfying the replacement
condition of `CartanCountingStatement` for $X_n$. The count now yields
compact open truncations $D$ with common approximate fiber mass $m$ to
any prescribed relative accuracy for the prescribed compact translates of
$T$. It covers $D\cap X_n$ by at most $A_0(n+1)^d m$ double cosets of $K$,
with $A_0,d$ independent of $n$, those translates and the accuracy.
