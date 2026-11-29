# Fixed fine levels and the supports of σ-discrete series

Let \(E\) be a finite extension of \(\mathbf Q_p\) with supplied local-field
topological data, and a cyclic extension of a topological field \(F\) with
the module topology. Let \(\sigma\) generate \(\operatorname{Gal}(E/F)\).
Fix a block shape of positive rank and a compact open subgroup in every
block. `SigmaDiscreteSupportFixedLevelStatement` concerns smooth complex
representations whose lift has exact support given by supercuspidals
with nonzero fixed vectors at the specified subgroups. If a determinant
unramified twist of the representation is a σ-discrete series, the
representation is equivalent to a determinant unramified twist from
one finite family of smooth irreducibles. The ambient representation
needs no fixed vector at a prescribed level. The base-field, extension-field
and ambient carrier universes are independent, and the support relation
uses the maximum of the extension-field and carrier universes.

Henniart–Lemaire, *Changement de base et induction automorphe pour
GL_n en caractéristique non nulle* (2011), II.4.6 (printed p. 88), and
Arthur–Clozel, *Simple Algebras, Base Change, and the Advanced Theory of
the Trace Formula* (1989), Ch. 1, Lemma 2.8 (printed p. 17), describe
σ-discrete series as normalized products along orbits of square-integrable
representations. The segment classification of those seeds supplies a
supercuspidal start in the exact support of the product, as expressed by
`sigmaOrbitSegmentSupport`. Support membership identifies this start with
one of the supplied supercuspidal blocks. Both the segment length and orbit
length divide the ambient rank. For each choice of block and lengths,
`segmentOrbitFixedLevel` gives a finite set of irreducible representatives.
The proof takes the union of those sets.

The extension to essentially σ-discrete series uses
`IsSupercuspidalSupport.characterTwist`. An unramified determinant character
is trivial on every specified compact subgroup, so the twisted
supercuspidals have the same fixed spaces. After applying the finite cover,
the proof composes determinant characters to transport the equivalence back
to the original representation.
