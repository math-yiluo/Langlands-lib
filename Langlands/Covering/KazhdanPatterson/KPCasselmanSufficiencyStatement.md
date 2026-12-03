# Strict Jacquet spectral sufficiency on a finite cover

`KPCasselmanSufficiencyStatement` gives a sufficient condition for the
square-integrability of smooth-dual coefficients of a genuine smooth
representation with unitary central character. It uses any Borel Haar
measure on the quotient by the actual centre of the locally split cover.
The coefficient group is the group of \(n\)-th roots of unity, with \(n\)
invertible in the local field.

For each cut after coordinate \(j\), take the normalized Jacquet module
for the upper parabolic with block sizes \(j,r-j\). `kpLeviPrefixUniformizerPower`
in this Levi lifts \(\operatorname{diag}(\varpi I_j,I_{r-j})\) and raises the
lift to the \(n\)-th power. This produces a central element whose projection
has first block \(\varpi^n I_j\). Its adjoint action contracts the upper
unipotent radical. More generally the same construction takes the
uniformizer on any initial collection of blocks of a standard Levi.

For the action of this element on each actual normalized Jacquet module,
the hypothesis requires that every vector be killed by a monic polynomial
whose complex roots all have absolute value strictly below one. This includes
zero Jacquet modules and allows generalized eigenvectors. It records local
finiteness along each tested ray explicitly. For a finite filtration with
scalar action on the successive quotients, the polynomial can be the product
of the corresponding linear factors.

The source is Ban and Jantzen, *The Langlands quotient theorem for finite
central extensions of p-adic groups*, §3.2 and Theorem 3.4, printed pp. 326–327.
The theorem there tests the exponent cone using all standard parabolics of
an irreducible admissible representation in characteristic zero. The
formulation here uses the fundamental gaps of the dominant diagonal chamber
for general linear groups and the good-order canonical splitting of their
unipotent radicals. Since the gaps generate the chamber modulo scalars,
finite-exponent decay in each gap is the relevant square-integrability
bound. The normalization is the inverse square root of the modulus in §3.1,
as implemented by `kpNormalizedJacquet`. Kaplan, Lapid and Zou, printed p. 1082,
use the sufficient direction for the cosocle of a genuine segment product.
