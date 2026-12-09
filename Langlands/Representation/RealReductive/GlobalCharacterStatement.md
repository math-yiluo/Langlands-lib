# Global character and trace class from bounded compact-type multiplicities

`Langlands.RealReductive.GlobalCharacterStatement` is S2.5 of the
[real reductive groups design](../../../notes/representation/real-reductive-groups-design.md).
It takes a linear real reductive group of inner type and an admissible
Hilbert representation with `HasKTypeMultiplicityBound R π C`. This bound
uses every continuous irreducible complex matrix representation `τ` of the
full maximal compact subgroup, and compares the finite dimension of its
space of intertwiners into `π` with `C` times its dimension.

The conclusion `HasGlobalCharacter R π μG` includes trace class of the
operators on all ordinary compactly supported smooth tests and the
distribution property of their trace. Every covariant test also gives a
trace-class operator over `⁰G`. For split action by `χ⁻¹`, `sliceCharacter`
gives the trace on the tests covariant by `χ`. Each domain uses its own
Haar measure.

Knapp's trace-class theorem applies to connected groups. For the passage
to a disconnected group, `G⁰ = K⁰ exp 𝔭` identifies `G/G⁰` with the finite
group `K/K⁰`. Frobenius reciprocity bounds the multiplicities on restriction
to `G⁰` by `C [K:K⁰]` times the dimensions of the `K⁰`-types. The ordinary
integrated operator is a finite sum of translates of the operators on
`G⁰`. The compact-centre slice uses the factor `⁰G` with the same maximal
compact subgroup.

## Source

A. W. Knapp, *Representation Theory of Semisimple Groups* (1986),
Theorem 10.2, printed p. 334, gives trace class and the ordinary character
distribution in the connected setting. Theorem 8.1, printed p. 205, gives
the bound with `C = 1` for the connected irreducible unitary case. Source ID
`knapp-1986-representation-theory-semisimple-groups`, PDF SHA-256
`a8ae5776789005035f477f7ea79ee4a268ad43b2d84a607d55b4bedf763dbe75`.
