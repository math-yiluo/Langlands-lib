# The corrected section and the L-embedding

`SectionProductStatement` isolates the extension calculation in Kaletha,
*Covers of reductive groups and functoriality*, §3.1, equations (3.1.1)–(3.1.4),
pp. 45–47 (`kaletha-covers-2209-14357-v2`, SHA-256
`0af7344c026fe891dba6789fccf2cdbd1dfa71a114f0bba1009a42f9290764c1`).

Write $1\to\widehat H\to\mathcal H\to\Gamma\to1$ for `S` and identify the
kernel with its image. Given a section $s$ and a cochain $x$ with values
in $\widehat H$, `correctSection` is
$p(\sigma)=x(\sigma)^{-1}s(\sigma)$. The section need not be a homomorphism.
The type `SectionProduct p` consists of coordinates $h\boxtimes\sigma$.
Its group structure comes from the bijection with $\mathcal H$ given by
$h\boxtimes\sigma\mapsto h p(\sigma)$. The left factor set $z_p$ is defined
by the first coordinate of $p(\sigma)p(\tau)$.

Suppose conjugation by $p(\sigma)$ on $\widehat H$ gives a group action
$\theta$. Then `IsCentralModel` asserts that $z_p$ is central, satisfies
the two-cocycle identity, and gives the product
$$
 (h\boxtimes\sigma)(k\boxtimes\tau)=
 h\theta_\sigma(k)z_p(\sigma,\tau)\boxtimes\sigma\tau.
$$
The statement computes the central cocycle as
$$
 z_p(\sigma,\tau)=z_s(\sigma,\tau)
 [x(\sigma)\theta_\sigma(x(\tau))x(\sigma\tau)^{-1}]^{-1}.
$$
For the Tits section and a toral lift of the pinning correction this is
the sign convention $z\cdot\partial x^{-1}$ of (3.1.4). Replacing $x$ by
$y$ inducing the same action changes coordinates by the central cochain
$x^{-1}y$. The specified isomorphism commutes with realization in $\mathcal H$.

For a `StandardEndoscopicDatum` in `Langlands.Endoscopy.Data.Basic`,
`datumExtension` constructs the exact sequence with kernel `D.dual` and
middle group `D.group`. Surjectivity follows from `D.split`. The second
part uses any choice of matrix lifts $(n(\sigma),\sigma)$ in `D.group`
and gives the injective homomorphism into `L.group` with formula
$$
 h\boxtimes\sigma\longmapsto
 (h x(\sigma)^{-1}n(\sigma),\sigma).
$$
Its image in the ambient matrix product is exactly `D.group`. This formula
uses the matrix part of the **whole** lift, including the Weil action in
the matrix realization. For this image assertion no pinning hypothesis
is needed. The calculation is algebraic and does not select Tits lifts,
construct a pinning or identify a cover on rational points.
