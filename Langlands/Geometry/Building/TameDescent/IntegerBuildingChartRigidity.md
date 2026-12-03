# Rigidity of chart comparisons

In §9.2.1 of *Bruhat–Tits Theory: A New Approach* (2023), Kaletha and Prasad
use Proposition 7.9.5 to give the semilinear coefficient action on the
maximal unramified building (printed pp. 325–326, PDF pp. 356–357).
`IntegerValuationBuildingData.chartIso_eq` proves a rigidity result used
to compare two formal realizations of that building. Two chart isomorphisms
of integer-valued buildings agree if they induce the same surjective
homomorphism of rational points and both valuations attain order one.

The chart formula gives equivariance and shows that both maps preserve
interpolation in a common apartment. A vertex in the first image is the only
point fixed by its one-stabilizer. Surjectivity of the point homomorphism and
equivariance show that this stabilizer also fixes the second image. On each
source apartment the equalizer contains every vertex and is convex because
interpolation is independent of the target chart. The convex hull of the
vertices of each closed facet lies in the equalizer, including in rank zero.
