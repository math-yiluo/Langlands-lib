# Splitting tensor two-cocycles after a Weyl twist

For a representation $\psi$ of $\Gamma=\operatorname{Aut}(K/F)$ on an
additive group $N$, `SplitsTensor ψ` says that every locally constant
two-cocycle $c$ in $A=K^\times\otimes_{\mathbb Z}N$ admits a locally
constant cochain $f$ with
$$
c(\sigma,\tau)=\sigma f(\tau)-f(\sigma\tau)+f(\sigma).
$$
Here $\sigma$ acts diagonally through its action on units and $\psi$ on $N$.
The tensor product in Lean uses the universe lift of the integers. The
definition uses the explicit cocycle identity and requires no normalization.
This is the splitting condition used to correct a normalizer cochain in
`LocalDuality.NormalizerCocycleLiftProof`, expressed independently of the
choice of finite Galois level. It also allows correction to a specified
central defect in the construction of the reductive invariant.

`exists_twist_splits` assumes a separable closure $K/F$ and a local
invariant as in `IsLocalInvariant`. It takes a reduced root datum with
finite root index set, integral coroot span equal to the entire coweight
group $N$, no nonzero coweight killed by all roots, and $N$ free over the
lifted integers. For an action $\rho$ by root datum automorphisms with
open kernel, it constructs a locally constant Weyl group valued function
$w$ for which $g(\sigma)=w(\sigma)\rho(\sigma)$ is multiplicative and
`SplitsTensor` holds for the coweight action of $g(\sigma^{-1})$. The
inverse accounts for the contravariant coweight maps.

* Over a nonarchimedean local field, `ellipticWeylTwist` supplies $w$ with
  no nonzero fixed coweight. The twisted action is trivial on a neighborhood
  of the identity by local constancy of $w$ and openness of the kernel of
  $\rho$. The Krull topology gives a finite Galois level there. Enlarge this
  level by one for $c$ from `AnisotropicTorusH2.exists_finiteGalois_rightInvariant₂`.
  Now `NormalizerCocycleLift.exists_coboundary_tensor` gives a cochain
  invariant under right translation by an open fixing subgroup.
* Over a field isomorphic to the reals, use `negative_twist` at conjugation
  and the identity Weyl element at one. Multiplicativity reduces to the
  square of the twisted involution. `real_norm` and `order_two_coboundary`
  from [RealTwist](RealTwist.md) give the required splitting.
* Over a field isomorphic to the complex numbers, the group is trivial and
  the constant cochain with value $c(1,1)$ suffices.
