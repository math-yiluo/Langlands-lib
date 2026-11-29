# Finite conductors and conductor strata for numerical injections

`exists_supercuspidalConductor` identifies the first fixed level of
every supercuspidal class over a p-adic field with a natural number
in `WithTop ℕ`. The proof takes a representative of the class, scales
a unitary additive character to integer conductor, and uses the
genericity of the representation for that character. The p-adic
supercuspidal conductor theorem supplies a nonzero fixed space at a
natural level. This proves existence of a newvector level, so the
first fixed level is the natural `newvectorConductor`.

`conductorOrbitEquiv` takes a surjective numerical injection and
existence of an Artin conductor for every Weil class of the given
rank. It gives an equivalence between the two unramified-twist orbit
strata at each specified natural conductor. The two maps from Weil
classes of that conductor take their own orbit and the orbit of their
image. The map to the supercuspidal stratum is surjective because
every automorphic class has a preimage, and the finite conductor of
that preimage must equal the prescribed conductor by preservation.
The two maps identify the same pairs of classes because the numerical
map is injective and intertwines unramified twists. The equivalence
uses the exact conductor, including the distinction between zero and
one in rank one.

The first assertion uses the supercuspidal case of Jacquet,
Piatetski-Shapiro and Shalika, *Conducteur des représentations du
groupe linéaire*, Théorème (5.1)(ii), printed p. 211
(`jpss-1981-conductor`). The second follows from the conductor and
twist compatibilities of a bijective injection in Henniart (1988),
Théorème 1.2, printed p. 498 (`henniart-1988-numerical`).
