# The twisted diagonal on one ordinary Fourier component

`OrbitSectionPairing` states a coefficient formula for the inner integral
of `OrbitChambers`. Take a characteristic-zero nonarchimedean local field,
a source space $X$ with admissible character $\omega$, a system $s$ of
ordinary Fourier data, a single component $t$ and compact tests $h,f$.
Write $G$ for the rational points and $Z$ for the fixed center.

`OrbitSection.Space` is the space of smooth coherent sections on $t$.
`transform` takes the $t$ component of the ordinary Fourier transform of a
compact test, with the smoothness assertion supplied by
`fourierFamily_mem_componentSpace_of_compact_eq`. Let $A$ denote `action`,
the product representation on this component. On the corresponding packet
$A(a,b)$ acts by evaluating at $b^{-1}ya$. Let $B$ be the sesquilinear
`GlobalForm.componentForm`, conjugate linear in the first argument. This
form already includes the density and the inverse formal degree. It omits
the scalar `sourceWeight` used when summing over ordinary indices.

Let $d_0g$ be the Haar measure of mass one on the source compact of $s$ and
$c$ the scalar such that $dg=c\,d_0g$ for the ambient measure of $X$.
`coefficient` on sections $v,w$ is

$$
 C(v,w;g)= c\,\omega(g)\,\overline{B(A(\alpha(g),g)v,w)}.
$$

The proposition asks for the equality

$$
 \int_G \overline{f(y)}\,\omega(g)\,
   \operatorname{orbitCharacter}(h)(g^{-1}y\alpha(g))\,dy
 = C(\widehat h_t,\widehat f_t;g)
$$

for every $g$. It also asks that the function on $G/Z$ obtained by using
`q.out` be continuous and that pulling it back recover the same coefficient
everywhere. These last two conclusions concern the indicated transforms of
tests. The statement makes no assertion about the asymptotics of the outer
integral.

The motivation is J.-L. Waldspurger, *La formule des traces locale tordue*,
arXiv:1205.1100v2 (`waldspurger-2012-formule-traces-locale-tordue`, SHA-256
`1b9968515769449494c58d418cd3ddf79bbeed48f2b8b4ff02d2de8d81abc89d`),
§§3.2–3.3 pp. 49–50. The first test there is $f$ and the second is $h$.
This is an internal formulation before choosing bases. It combines the
ordinary packet identification `componentPacket_eq_characterOrbitIntegral`,
product translation `componentPacket_translate` and the normalized pairing
`packet_pairing_eq_componentForm`. The conjugation of the pairing puts $f$
in the conjugate-linear slot. The quotient assertion uses triviality of
$\omega$ on the fixed center.
