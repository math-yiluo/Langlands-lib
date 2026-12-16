# Realizing last inversion on a marked compact torus

`Langlands.Endoscopy.Real.realEllipticTwistedInvariant` proves
[`RealEllipticTwistedInvariantStatement`](RealEllipticTwistedInvariantStatement.md).
Fix a signed real plane chart $e$ and a compatible complex chart $E$. Write
$r(u)$ for `e.rotate u` and $\theta$ for `compactReflection m`, which inverts
the last circle coordinate and fixes the others. The real isometries inducing
$\theta$ form the coset $r((S^1)^{m+1})J$, where $J$ is the real isometry
constructed below. Every element of this coset has determinant $-1$.

## The last swap on real vectors

In `real_mirror` let $L$ fix the first $m$ planes and send $z$ on the last
plane to $s_*\bar z$, where $s_*$ is the sign indexed by `none`. The map is
real linear and involutive. For either sign, the last summand of the signed
form is unchanged because

$$
\operatorname{Re}\big((s_*\bar z)\overline{(s_*\bar w)}\big)
=\operatorname{Re}(\bar z w)=\operatorname{Re}(z\bar w).
$$

Transport through the chart gives the real isometry $J=e^{-1}Le$.
By `E.real`, a real vector with last coordinate $z$ has last isotropic pair
$(z,s_*\bar z)$. Its image under $J$ has pair $(s_*\bar z,z)$. Thus the
complex isometry `E.mirror` agrees with $J$ on real vectors.

The inclusion of circle tuples into the complex torus respects last inversion
since `Circle.toUnits` preserves inverses. In `mirror_action` we therefore
restrict `E.mirror_rotate` to real vectors. Using `E.rotate_real` and injectivity
of the coordinatewise inclusion into the complex space gives

$$
Jr(u)=r(\theta u)J.
$$

## Realizations and uniqueness

On a real vector the complex twisted element first applies the swap and then
the rotation. The two restriction identities give

$$
\texttt{E.Realizes}\;\delta\;u \quad\Longleftrightarrow\quad \delta=r(u)J,
$$

since two real isometries agreeing after the inclusion agree on every vector.
This gives existence and uniqueness for each $u$.
[`ComplexChart.det_realizes`](RealEllipticRegularStatement.md) gives determinant
$-1$ for every realization. It compares the complex and real matrices on basis
vectors and uses the determinant of the swap. The lemma has no regularity
hypothesis. By `notMem_special_iff` the realization lies outside the special group.

Now suppose $\delta r(u)=r(\theta u)\delta$ for all $u$. For any $v$ choose
$u$ with $v=\theta u$. Then

$$
(\delta J^{-1})r(v)J=\delta r(u)=r(v)\delta=r(v)(\delta J^{-1})J.
$$

Cancelling $J$ shows that $\delta J^{-1}$ centralizes every marked rotation.
The [rigidity theorem](RealEllipticEmbeddingProof.md), via
`realEllipticEmbedding.centralizer`, gives $\delta J^{-1}=r(a)$ for some
circle tuple $a$. Hence $\delta$ realizes $a$. Cancelling $J$ and applying
`e.rotate_injective` proves uniqueness of $a$. Conversely, every $r(a)J$
induces $\theta$ by the identity for $J$ and commutativity of rotations.

## Scope

The outer coset in Atobe–Gan–Ichino–Kaletha–Mínguez–Shin, Appendix E.1,
pp. 195–196 (`agikms-2410-13504-v3-pdf`, SHA-256
`7aef44234d64dd4ba0099989d20ad945b4d692287da4d29cff289862b2945b23`),
provides the real even orthogonal setting. Kaletha–Mezo use a torus element
with a specified automorphism in Proposition 5.1.1, p. 31, and a transported
twisted element in §6.10, pp. 74 and 79 (`kaletha-mezo-2605-06922-v1-pdf`,
SHA-256 `30ef61d5cb8797556d41b801b90eb2ce0f7bc05b1f7c6ea03c39b378290b2a2e`).
This calculation recovers the torus coordinate for the prescribed involution
in the signed plane model. The cohomological pairing and the character
identity are separate from this normalizer calculation.
