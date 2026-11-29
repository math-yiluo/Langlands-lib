# Effective descent of group schemes with an equivariant ample line bundle

`FpqcPolarizedGroupSchemeEffectivityStatement` concerns a flat, surjective
and quasi-compact morphism of affine schemes and an actual Čech datum on
a smooth separated group scheme of finite type over the cover. Given an
equivariant ample line bundle, the statement asserts the existence of a
compatible smooth separated group-scheme solution of finite type.
The schemes and relation are in the same universe.

The theorem `fpqcPolarizedGroupSchemeEffectivity` proves this statement.

Use the source and target of the datum as the two projections of a
scheme equivalence relation. The source pullback square, pasted with the
base overlap square, gives the cartesian condition for section descent.
Ampleness supplies for each point a positive tensor power and a section
generating there. Section descent gives a section of the same tensor
power whose generation open contains the point and is invariant. That
open is quasi-affine by ampleness. Gluing the quotients of these opens gives
the cartesian scheme solution. Descent of the group operations on that
solution yields the group-scheme solution and reflection of its structural
properties.

This is the group-scheme use of Bosch, Lütkebohmert and Raynaud,
*Néron Models* (1990), §6.1 Theorem 7, printed p. 138 (PDF p. 145), in
§6.5 Theorem 1 and its proof under condition (a), printed pp. 157 and
160 (PDF pp. 164 and 167). The Library uses the invariant-section coalgebra
construction to obtain the invariant quasi-affine opens. The literature
ID is `bosch-lutkebohmert-raynaud-1990-neron-models` and the file SHA-256
is `16d0701b4192ae9db91d083c1df69c0492b00a994aee7bcb0abca365d859d529`.
