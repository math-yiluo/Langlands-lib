# Flat coefficient tests from one parabolic pair

`FlatWeylTestsStatement` reduces the separate tests for normalized
induction in stages and `FactorFlatTests` for a moving product factor
to expansions of a single entry of a same-Levi family. This is a
consequence of parabolic covariance and compact restriction.

Let $w$ transport the Levi of $P$ to the Levi of $Q$. Write $D$ for
the pullback of $Q$ to the Levi of $P$. Take a line
$\pi_z(m)=\exp(z a(m))\pi_0(m)$ on one carrier and a subgroup $K$
with $G=DK$. Assume the entry $R_{D|P}(z)$ has both a meromorphic
expansion on the complex line (`MeromorphicEntry`) and a holomorphic
expansion at zero (`HolomorphicEntryAt`), in flat families for $K$.
Assume the scalar $\kappa$ is meromorphic on $\Omega$ and analytic at
zero. For the normalized Weyl operator
$$
 N_z = \kappa(z)L(w) R_{D|P}(z),
$$
all evaluations on flat families paired with linear forms on the
inducing space are meromorphic on $\Omega$ and continuous at zero.

If $P$ is closed with continuous Levi projection, $K$ compact open,
$G=PK$ and $a$ continuous and additive, this also gives
`FactorFlatTests` for $N_z$ on the smooth induced spaces with their
half-modulus twists. These additional conditions give the extension
of any source section at zero to a flat family. No Weyl integral or
choice of quotient measure is required for these coefficient assertions.
