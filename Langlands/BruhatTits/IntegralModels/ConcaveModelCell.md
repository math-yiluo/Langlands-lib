# Ordered multiplication and congruence at ordinary concave depths

`CellFactorizationAt B hT x g` is the point form of the open-cell factorization at one real
function `g`: for every generic cocharacter and injective enumerations of the indivisible
roots of both signs, an element of \(G(K)_{x,g}\) that is an ordered product of depth-zero
factors (negative root groups, the depth-zero torus term, positive root groups) has each
negative and positive factor in the block \(U_{a,x,g(a)}U_{2a,x,g(2a)}\) of its root and the
torus factor in the torus term at depth \(g(0)\). `DepthMoyPrasadCellFactorizationStatement`
asserts this for every \(g\) concave on \(\Phi\cup\{0\}\) and nonnegative on the relative roots;
`cellFactorizationAt_of_statement` specializes it.

`TorusRootModelFamilyData.isOpenImmersion_concaveCell` assumes the cell factorization at
\(g\). It considers a smooth model
\(\mathcal M\) with integral points \(G(K)_{x,g}\) for nonnegative ordinary
concave \(g\). Extension of homomorphisms from smooth models gives the map
from \(\mathcal M\) to the depth-zero model and maps from the factor models
at \(g\) to their depth-zero counterparts.

An integral point of \(\mathcal M\) mapping to the coarse cell gives a
product of coarse factors on generic points. The assumed cell factorization at
\(g\) puts each factor in the corresponding factor set at \(g\).
Injectivity on generic points of the factor inclusions and on integral
sections identifies each coarse coordinate with the image of its lift.
`isOpenImmersion_orderedMultiplication_of_cellPullback` then identifies
ordered multiplication with the inverse image of the coarse cell.

`congruenceSubgroupAt_le_depthMoyPrasad`, again assuming the cell factorization at \(g\),
chooses a generic cocharacter and
enumerates the indivisible roots of each sign. The congruence factorization
for an ordered open immersion expresses a point of the \(n\)-th congruence
subgroup of \(\mathcal M\) as a product of the \(n\)-th congruence subgroups
of these factors and of the torus. The factor models identify their
images with the sets at \(g+n\), all contained in \(G(K)_{x,g+n}\).

The congruence factorization is the higher-level version of Kaletha and
Prasad, *Bruhat–Tits Theory: A New Approach* (2023), Lemma 8.5.3, printed
p. 311 (PDF p. 342). The inverse image of the coarse cell comes from the
point implication described in `KPConcaveCellFactorization`.
