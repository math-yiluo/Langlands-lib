# Quotient measures on the Levi faces

`CentralizerArrangement.CoverCells.Heights.Measures` records how the
Lie rows on all faces use the same stabilizer measure. This is an
auxiliary construction for the weighted descent of Waldspurger,
*À propos du lemme fondamental pondéré tordu* (2009), §4.4,
pp. 144–147.

Fix the heights, a family of representatives in the common Levi, and
one `OrbitMeasure` for each image in the covering group. The ambient
Haar measure is `groupHaar D.S`. Its integral subgroup has volume one.
Each orbit measure specifies Haar measure on the closed stabilizer,
invariant under right translations as well, and quotient measure
satisfying the Weil formula. These data are supplied on the cover.

## Restriction to one face

The inclusion of the cocharacter Levi is a closed immersion. On
rational points it embeds the stabilizer into the covering group.
Equality of its image with the full stabilizer gives a topological
group isomorphism `RationalLie.subgroupEquiv`. Push the given
stabilizer Haar measure back along its inverse. This preserves right
invariance, and pushing forward along the inclusion gives the
original measure on the stabilizer in the ambient group.

`RationalLie.haar_right` uses triviality of the adjoint determinant
and the modular character formula to obtain right invariance for
Haar measure on a connected reductive group. The cocharacter Levi
is connected reductive by `dynamicCentralizerReductive`. Thus
`RationalLie.quotient_exists` applies to its normalized Haar measure
and the transported stabilizer measure. In `CellRow.exists_comparison`
the resulting quotient measures form a full row, with a comparison
for each index.

## Simultaneous choice and evaluation

`Heights.rows` embeds the representatives into each face. Their images
in the cover agree with the original images. Transport by this equality
identifies the corresponding orbit measures, including the dependent
quotient measures. The stabilizer and Lie centralizer results of
`CoverComparison` now give all the hypotheses for the single face
construction. Choosing its outputs for every face proves `exists_measures`.

`Measures.family` inserts the prescribed complex factors.
In characteristic zero, given `CellFaceStatement`, continuity of the
adjoint action and closedness of the selected orbit, `Measures.faces`
constructs the integral faces for that index. Regularity of the cover
quotient measure and local compactness of the quotient imply local
finiteness. The descended weight at each quotient representative is
the original twisted weight evaluated at its image. The construction
does not identify the supplied cover orbit measures with measures on
the twisted group or derive the complex factors.
