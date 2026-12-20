# Lie splitting data on a matching stable class

Use the simply connected geometric group $S$ acting on the Lie space and
a rational base point $x$ with commutative stabilizer identified with $A$.
For the splitting term of Kottwitz, *Transfer factors for Lie algebras*,
§§5.3–5.6, write $g$ for the conjugator taking the torus pinning to the
rational pinning. Write $m_\sigma=r_\sigma n_\sigma$ for the product of the
coroot term with the Springer representative, and $u_\sigma=g^{-1}\sigma(g)$.
`LieSplitting` takes the pinned splitting identity

$$m_{\sigma\tau}=m_\sigma u_\sigma\sigma(m_\tau)u_\sigma^{-1}$$

and membership of $m_\sigma u_\sigma$ in the stabilizer as data. The
individual products are parameters. The structure also includes local
constancy of $m$ and of the orbit maps of the Galois action on $S$.
`raw_cocycle` multiplies this identity by $u_{\sigma\tau}$ and cancels to
obtain the cocycle law for $v_\sigma=m_\sigma u_\sigma$. `raw_lc` checks
local constancy before restricting to the stabilizer.

## Choice of sign and transport

For the positive character $\chi$ on classes of left transporters used
in [LieOrbitFactor](LieOrbitFactor.md), `inverse` represents $v^{-1}$
in $A$. The base value of `orbit` is $L\chi([v^{-1}])$ with the explicit
Lie product $L$ supplied separately, omitting the discriminant. This uses
the inverse character relative to Kottwitz's §5.6 and (5.1). Indeed, for
a left transporter $a$, the element $h$ of (5.1) is $a^{-1}$ and
$h\sigma(h)^{-1}=a^{-1}\sigma(a)$.

`atTransporter` multiplies $v^{-1}$ by this transporter cocycle. In
`coord`, commute the two terms inside $A$ and conjugate into the new
stabilizer. The result is

$$\left(a m_\sigma a^{-1}(ga^{-1})^{-1}\sigma(ga^{-1})\right)^{-1}.$$

Thus the new cocycle is exactly the inverse splitting cocycle obtained
with the transported data. `value` applies multiplicativity of $\chi$
to give $L$ times its evaluation on this class.

## Integral specialization

Suppose $v$ takes values in an equivariantly embedded group of integral
points and is trivial on inertia. For compact Galois group, `class_one`
lifts $v$ through the injection, checks local constancy by injectivity
and uses [the integral Lang argument](UnramifiedCocycle.md) with the
given Frobenius and Lang surjectivity. The resulting coboundary has
inverse a coboundary in $A$. Hence the class used by `orbit` is neutral.
