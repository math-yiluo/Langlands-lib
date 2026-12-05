# The split-centre character of the Harris packet

Kottwitz fixes the inverse coefficient central character and the dual coefficient
infinitesimal character in the archimedean packet. These conditions are described
in Section 3 of *On the λ-adic representations associated to some simple Shimura
varieties* (1992), printed pp. 657–659. The split-centre comparison follows by
differentiating along the central positive real scalar curve \(t\mapsto e^t\).

`HarrisSplitInfinitesimalCharacterStatement` says that if the algebraic
coefficient representation is irreducible with central character \(\chi\) and
the Hilbert representation has central character \(\chi^{-1}\), then the split
generator acts on the dual coefficient module and on the Hilbert finite vectors
by the same scalar.

The proof evaluates the algebraic action on the scalar curve over the algebra of
complex coefficient curves. Its first jet is the dual-number tangent of the
split generator. Evaluating with a vector and a linear functional gives the
ordinary derivative of the resulting scalar function. A vector paired with a
functional of value one gives differentiability of the scalar character.
Separation by linear functionals shows that its derivative \(c\) acts as \(c\)
times the identity on the coefficient module, and dualization gives \(-c\).
On the Hilbert finite vectors, multiplying the orbit curve by the coefficient
character gives a constant curve. The product rule identifies the split
generator action there with \(-c\) times the identity as well.

`hasDualInfinitesimalCharacter_iff_normOne_of_centralCharacter` applies this
agreement to the comparison in `HarrisKottwitzNormOneInfinitesimal`. Under the
stated central characters, equality of the full infinitesimal characters is
equivalent to equality after restricting the Lie actions to the norm-one
subalgebra.
