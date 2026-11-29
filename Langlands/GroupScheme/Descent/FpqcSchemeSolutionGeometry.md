# Geometric properties of a scheme solution along an fpqc cover

The structure morphism of the supplied group is the base change of the
structure morphism of the quotient. `fpqcGeometry` applies descent of smoothness,
separatedness and local finite type along a flat, surjective, quasi-compact map.
Quasi-compactness uses descent along a surjective quasi-compact map. Local finite
type and quasi-compactness together give finite type.

`exists_fpqcSolution` equips the quotient with the descended operations and uses
these properties for the same quotient's structure morphism. This implements
the geometric assertions of Bosch, Lütkebohmert and Raynaud, *Néron Models*
(1990), §6.5 Theorem 1, printed p. 157. Section 6.4, printed p. 152,
cites EGA IV, 2.7.1 and 17.7.4, for the descent of these geometric properties. The literature ID is `bosch-lutkebohmert-raynaud-1990-neron-models` and
the retained file SHA-256 is
`16d0701b4192ae9db91d083c1df69c0492b00a994aee7bcb0abca365d859d529`.
