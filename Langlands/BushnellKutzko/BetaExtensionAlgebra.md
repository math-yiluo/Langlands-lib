# Character comparison for `β`-extensions

C. J. Bushnell and P. C. Kutzko, *The admissible dual of GL(N) via compact open
subgroups*, Annals of Mathematics Studies 129 (1993), (5.2.2)(i)–(ii) and its
proof, printed pp. 166, 175 (PDF pp. 178, 187), and the dimension formula
(5.1.8), printed p. 160 (PDF p. 172). The retained source
`bushnell-kutzko-1993-admissible-dual-gln` has SHA-256
`811693b94c03fcbc2cfe33955bc5a00b0fc0b5645ca343f8cc1a3c6511de9c73`.

`betaExtension_iff_intertwined_character_twist` is the character comparison
step of (5.2.2)(ii). It assumes that `η` is irreducible, `J^1` is normal in `J`,
and `intertwiningSpace η η y` has dimension one for every centralizer unit
`y`. It compares a given `β`-extension `κ` with a smooth, finite-dimensional
representation `κ'`. If `κ'` is a `β`-extension, the comparison of equivalent
irreducible restrictions gives the character of `J` trivial on `J^1`. The
dimension hypothesis forces that character to intertwine on the centralizer.
Conversely the twisting character preserves the restriction to `J^1`, and
its agreement on the ambient intertwining intersections preserves the
nonzero intertwining maps for `κ`.

`isBetaExtension_of_equiv` transports the dimension and smoothness,
restriction isomorphism, and ambient intertwining along a representation
equivalence. `betaExtension_on_coordinates` applies this to a finite basis,
obtaining the coordinate model `Fin d → ℂ` for any supplied beta extension.
