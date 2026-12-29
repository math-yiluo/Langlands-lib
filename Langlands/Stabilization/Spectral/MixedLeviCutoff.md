# A mixed cutoff pairing on the norm-one Levi

`MixedLeviCutoffStatement` is the zero-twist, identity-translate case of
the integral estimate `exists_lintegral_leviPairingKernelOf_le`, with one
relatively truncated form and one untruncated form. This version keeps
the norm-one domain, as needed for one-sided unfolding in the discrete
spectrum.

Fix a connected reductive group over a number field, a maximal split torus
and generic cocharacter, the relative reflection data and the character
comparison at the minimal parabolic. Assume a maximal compact $K$ with
Iwasawa decomposition at every standard parabolic and positive torus
compatibility for every Siegel setup. Fix the closed matrix embedding,
smooth structure and differential commutator used for automorphy.

There is a threshold $c_0$ for all the following choices. Let $R\subsetneq Q$
be standard parabolics, indexed by nested finite subsets of the simple
roots, with their order witnessed in the standard family. Let $\varphi,\psi$
be square-integrable inducing forms for $Q$, and take $T$ with
$\alpha(T)>c_0$ for every simple relative root. In $M_Q(\mathbb A_F)^1$
let $E$ be the chosen left fundamental domain for the rational points of
the intrinsic parabolic corresponding to $R$. With $j$ the embedding of the
Levi and $dn$ its norm-one Haar measure, the conclusion is

$$
\int_E \left| (\Lambda^{T,R}\varphi)(j(n))\,
  \overline{\psi(j(n))}\,\tau_R^Q(H_0(j(n))-T) \right|\,dn < \infty.
$$

This integrand is the norm of `leviPairingKernelOf` at twist zero and
right translate $1$. The source of the bound is the strict negativity
of the exponents in the interpolation estimate for the truncated factor.
The other factor has a moderate chart bound with half-modulus multiplier,
so it contributes zero to the sum of relative exponential rates after the
modulus cancellation.
