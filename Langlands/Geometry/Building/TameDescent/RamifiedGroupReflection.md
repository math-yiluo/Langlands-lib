# Group reflection through ordered root factors

The positive-depth group over a finite Galois extension can be
reflected one factor at a time. Let \(K\) be the maximal unramified
field of a local field \(L\), finite Galois over a field \(k\), and let
\(G\) be an affine group of locally finite type over \(k\). Take
building data \(C\) for \(G_K\) whose centralizer of the maximal split
torus is a torus (`IsTorus C.centralizer.Z`), a point \(x\), a depth
\(r>0\) and a subgroup \(P\) of \(G(k)\). The theorem
`comap_minimalCongruentMoyPrasad_le_of_factor_reflection` has three hypotheses:
coefficient automorphisms preserve each algebraic root subgroup
setwise; they preserve the image of the centralizer setwise; and every point of
\(G(k)\) whose extension lies in one of the ordered depth-\(r\)
factor sets belongs to \(P\). It concludes that the preimage in \(G(k)\) of the minimal congruent
depth-\(r\) Moy–Prasad subgroup `C.minimalCongruentMoyPrasad hT x r` of
\(G(K)\) lies in \(P\).
`RamifiedGroupReflectionStatement` states the same assertion with
all data quantified, and `ramifiedGroupReflection` proves it.

The extended point is fixed by all coefficient automorphisms.
Take its ordered negative root factors, centralizer factor, and
positive root factors. An automorphism gives a second product
in the same ordered algebraic factors. Uniqueness of the
open-cell factorization identifies every conjugated factor with
the original one. Each thus has a lower rational preimage, and
the factor reflection hypotheses put each preimage in the
lower subgroup. Injectivity of rational extension identifies
their product with the original lower point.

The proof takes a generic cocharacter and enumerations of the
indivisible roots negative and positive on it. It uses
`minimalCongruentMoyPrasad_exists_orderedFactors` for the factorization,
`eq_of_orderedCellProduct_eq` for uniqueness of the ordered algebraic
factors, and `exists_rationalExtend_eq_of_fixed` for Galois descent of
the fixed factors.

The ordered filtration factorization is Kaletha–Prasad,
*Bruhat–Tits Theory: A New Approach* (2023), Proposition 7.3.12
(printed p. 250), and its application to the minimal congruent
filtration.
The registered source is `kaletha-prasad-2023-bruhat-tits-new-approach`
with SHA-256
`05ad9a284a2577b34d1a270228b74dfb28f520561ae7772d8f38dddb78938732`.
The reflection step is derived from uniqueness and Galois
descent of rational points.
