# Euler factors of the tame finite-place spherical integral

Propositions I.2.3(b) and I.2.4 of Kazhdan and Patterson's *Metaplectic forms*
give the convergence condition and the spherical integral formula. Assume
`|χᵢⱼ(πᵥ)| < 1` for every positive root inverted by the longest permutation,
where `χᵢⱼ` is the local power-root character and `πᵥ` is a uniformizer.
With the transported integral splitting and additive Haar measure giving
the valuation ring mass one, the long integral on the normalized canonical
tame spherical vector at the identity is the product of
`L(χᵢⱼ) / L(|·|ᵥ χᵢⱼ)` over these roots. The proof uses
the finite-place permutation lift in the transported integral level, the
tame Hilbert pairing on integral units, and the criterion that those units
detect additive order modulo the cover degree. Each power-root character
is trivial on the units because its defining torus section then lies in
the integral level, on which the canonical inducing datum is trivial.

`kpFinitePlaceAdelicPowerRootCharacter` restricts the power-coroot character
to ideles supported at the specified finite place. If a local central
character agrees with the adelic one on the embedded center, the local
power-root character is this restriction. The equality uses the comparison
of the powered coroot sections in `KPFinitePlaceSphericalData`.
