# The fppf torsor of local coordinates

For a single fppf cover $U\to S$, a group scheme $G/S$ and a natural
cocycle $\xi$ on pairs of lifts to $U$, `realize` constructs a torsor with
a section over $U$ and a prescribed compatible map to a $G$-scheme $X$.
It implements the sheaf descent needed for twisted points using coordinates
on tests with a chosen lift.

## Sections and gluing

For every $S$-scheme $T$, a `Family` assigns a coordinate $x(t,a)\in G(V)$
to every $t:V\to T$ and $a:V\to U$, naturally in $V$. The change of lift is
$$x(t,b)=x(t,a)\,\xi(a,b).$$
The presheaf `families` restricts by composing the first map. To glue
compatible families on a covering sieve of $T$, `families_sheaf` fixes
$(t,a)$ and pulls the sieve back along $t$. On an arrow $s:W\to V$ of
that sieve it evaluates the family supplied on $t\circ s$ at
$(1_W,a\circ s)$. The sheaf represented by $G$ glues these values to a
unique coordinate on $V$. Its separation gives naturality, the change of
lift identity and uniqueness of the resulting family.

## Translation and descent

The projection $T\times_S U\to T$ is an fppf cover by base change.
`descend` uses the singleton sheaf condition on this cover to descend a
natural assignment to pairs $(t,a)$ that is independent of $a$.
`descendHom` applies this to a represented sheaf. The corresponding
local equality tests are `ext_local` and `hom_ext_local`.

The group acts by left multiplication of every coordinate. For two
families $x,y$, the expression $y(t,a)x(t,a)^{-1}$ is independent of $a$,
since the right factors $\xi(a,b)$ cancel. It descends to the unique
$g\in G(T)$ taking $x$ to $y$. This gives simple transitivity.
The tautological family on $U$ has coordinates $\xi(t,a)$ by the
cocycle identity. Pulling it back along the second projection gives local
nonemptiness over each $T$, completing the fppf torsor `torsor`.

Suppose $m:U\to X$ satisfies $\xi(a,b)\cdot b^*m=a^*m$.
For each family $x$, the local expression $x(t,a)\cdot a^*m$ is then
independent of $a$ and descends to $T\to X$. Checking after pullback gives
naturality and equivariance. At the tautological section, the identity
lift yields $m$ because $\xi(1,1)=1$. The equality
$\xi(a,b)\cdot b^*\mathrm{taut}=a^*\mathrm{taut}$ follows coordinate by
coordinate from naturality and the cocycle identity.
