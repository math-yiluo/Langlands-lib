# Proof of the Weyl identification

`descentFixed` follows the chamber and transport argument of
Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*, vol. 2,
VII.8.4(7)–(9), pp. 921–922, in the supplied normalizer coordinates.

Call a lift in `L.B` based if its Weyl image fixes the coordinate $\mu$
and preserves its positive system. The diagram supplies such a lift for
each component. Chamber transport composes, inverts and commutes with the
pinned Galois action. Since normalization gives transport from
$\sigma\mu$ back to $\mu$ by $\omega(\sigma)$, the twisted translate
$\omega(\sigma)\sigma(w)\omega(\sigma)^{-1}$ of a based Weyl image $w$
again fixes $\mu$ and its chamber. In the connected centralizer Weyl
group only the identity preserves that chamber, by uniqueness in
`Chambers.adjust` applied to the identity.

If two based lifts have the same component, their quotient maps to this
connected Weyl group and still preserves the chamber. Their Weyl images
thus coincide. In the other direction equal Weyl images force the quotient
to have trivial component by the kernel hypothesis. Choosing a based lift
for each component now defines an injective homomorphism, since products
of based lifts are based. For a chamber-preserving $w$ take a normalizer
lift $x$ acting on the point as a torus element $t$. The product $t^{-1}x$
fixes the point and has Weyl image $w$. The centralizer and chart conditions
then give a lift in `B`.

The transport hypothesis supplies a representative of the Galois translate.
Its Weyl image preserves the chamber by the calculation above, so the
uniqueness argument computes the homomorphism on that translate. By
injectivity, a component with image $w$ is Galois fixed exactly when
$w\omega(\sigma)=\omega(\sigma)\sigma(w)$ for all $\sigma$. This is
`Intertwines w p p`. Restriction therefore gives a bijection from the fixed
components onto `Chambers.fix` for the normalized pair $p$. Substituting
its cardinality in the assumed `DescentComponentsStatement` gives
$|\mathrm{fibre}|\,\mathrm{rationalIndex}=|\mathrm{fix}(p)|$.
