# Dimensions in a geometric Chevalley decomposition

Fix an algebraically closed field `k`. The predicate
`Langlands.AbelianScheme.IsGeometricChevalleyQuotient G A q` on a homomorphism
from a commutative group scheme `G` over `k` to an abelian variety `A` records
the five properties in `CommutativeChevalleyStatement`. The underlying map is
smooth and surjective. Its scheme-theoretic kernel is smooth over `k`, affine
over `k` and connected.

`HasAffineDimension G δ` asks for such a quotient whose kernel has smooth
relative dimension `δ` over the field. Thus the number counts the whole
connected affine part, including the unipotent contribution. It is the number
used for the geometric fibre of the neutral component in Ngô §7.1.5.

`ChevalleyDimensionFormulaStatement` concerns a connected quasi-compact
commutative group scheme smooth of relative dimension `d` over `k`. It asserts
existence of an affine dimension. For **every** geometric Chevalley quotient,
there are natural numbers `δ` and `a` such that the quotient map and the kernel
have relative dimension `δ` over their respective bases, the abelian variety
has dimension `a`, and `d = δ + a`. This statement leaves independence of `δ`
from the quotient to a separate uniqueness assertion.

The formula is the dimension calculation underlying the term `2*(d - δ)`
in the amplitude inequality. Chevalley's theorem supplies a quotient. Smooth
maps with connected source have constant relative dimension, taking the fibre
at the identity gives the kernel, and smooth relative dimensions add in the
composite to the base field. This is also the calculation used inside
`Langlands.AbelianScheme.commutativeChevalleyTateRank`.

## Source

Ngô, *Le lemme fondamental pour les algèbres de Lie*, §§7.1.4–5, printed
pp. 111–112, and Proposition 7.3.2, printed p. 116.
`ngo-2010-fundamental-lemma-published`, SHA-256
`63ca68fc7eb1cc3797faeec044869838da310248be7332c47a1fd19ffc809309`.
