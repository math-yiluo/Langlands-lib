# An unramified torsor with two frames

Let $K$ be the separable closure of $F$. For an unramified finite
quotient $\pi:\mathrm{Gal}(K/F)\to\Gamma$ and a homomorphism
$\varphi:\Gamma\to\Delta$, `exists_unramifiedTorsor` gives a right
étale torsor for the discrete group $\Delta$ over the integers of $F$.
A frame $q$ over $K$ satisfies
$\sigma^*q=q\cdot\varphi(\pi(\sigma))$, where `galoisOver` is the
map induced by $\sigma$ on the spectrum. A frame exists over an
extension of the residue field as well.

Take $E$ to be the fixed field of the kernel of $\pi$. Infinite Galois
correspondence gives finiteness and the Galois property, since this
subgroup is open and normal. The quotient isomorphisms give a map
$\psi:\mathrm{Gal}(E/F)\to\Gamma$ whose composite with restriction
is $\pi$. The kernel contains inertia, so $E$ lies in the inertia fixed
field. By `finiteUnramifiedMaximality` this gives arithmetic
unramifiedness. The map of integer spectra is étale by
`finiteUnramifiedSpectralIntegers_etale` and surjective by
`integerMap_fpqc`. Compose it with `baseIntegerIso` in the inverse
direction to use the given presentation of the valuation ring.

The integer tensor product decomposition identifies the two projections
of the double overlap on each summand with the identity and the spectrum
of the corresponding Galois automorphism on the integers. Label the
summand for $g$ by $\varphi(\psi(g))$. The multiplication rule for
these automorphisms on spectra gives the hypothesis of
`exists_transition`. Apply `Transition.torsor` and restrict its
tautological section along the point defined by the inclusion of the
integers of $E$ into $K$. Precomposing this point with the spectrum of
$\sigma$ gives the point transformed by the restriction of $\sigma$
to $E$. Thus `Transition.taut_map` gives the displayed formula.

Finally, pull the cover back to the residue field. Surjectivity supplies
a point of the fibre. Its residue field is an extension of the base
residue field, and the tautological section restricts to the required
frame there.
