# Tame unit orbital transfer in arbitrary rank

`KPUnitHeckeUnrestrictedStatement` states the unit orbital comparison for
`GL_r` over a nonarchimedean local field of characteristic zero containing
a primitive `n`th root of unity, with `n` positive and `|n| = 1`. It allows
either orientation of the Hilbert pairing and any faithful complex
coefficient character.

The conclusion uses `KPUnitHeckeComparison`. For the determinant twist by
any integer `c` of the Steinberg model with the specified symbol, take a
normalized integral splitting and compatible central characters. The
covering character restricts to the coefficient character and pulls back
to the linear character under the scalar power lift. On each side take
the spherical unit, equal to one on the chosen compact subgroup, extended
by the inverse central character and zero off its central translates.
For every matrix `ξ` with `ξ ^ n` regular semisimple, the orbital integral
at `kpTwistedStarMap` of `ξ`, multiplied by the Weyl factor at `ξ ^ n`,
equals the linear orbital integral at `ξ` multiplied by the Weyl factor
at `ξ`. Both integrals use the same regular right invariant measure on
the left quotient by the centralizer of `ξ`.

This formulation extends the unit part of `KPHeckeIntegralStatement`
(Kazhdan and Patterson, *Towards a generalized Shimura correspondence*,
Corollary 5.4) by dropping coprimality of `n` with the composite integers
up to `r`. The motivation is the Appendix to Flicker, *On the symmetric
square, unit elements* (1996), pp. 520–522, on the endoscopic unit
identity and its sign correction. As discussed in `KPHeckeIntegralStatement`,
the correction concerns the intermediate base change calculation and leaves
the star map and the final orbital identity unchanged. This is a derived
statement in the Library's cocycle and measure conventions. This module
contains no proof of the extension.
