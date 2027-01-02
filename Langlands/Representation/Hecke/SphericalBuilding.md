# Translation operators from a split building

`building_data` constructs `TranslationData` for a compact open subgroup
containing a conjugate of the fixer of a special point $x$. It assumes the apartment
axioms, a split maximal torus with nonempty root system, and a Haar measure
invariant under right translations and inversion.

Choose a sector at $x$ using `split_grid`. Its regular point determines a
chamber incident to $x$, so the chamber parahoric is contained in the
fixer. Use the affine Iwahori Tits system for this chamber. The chamber
wall comparison and `simple_iff_wall` identify its simple generators
with the gallery generators. For a normalizer lift of any simple generator,
`panel_index` and `jump_index` identify the double coset index with
`residueIndex`. This common number is positive by compactness and openness
of the chamber parahoric and existence of a simple generator.

Use the same conjugation to embed the Tits system in the ambient group.
The chamber parahoric remains compact open, and `index_map` proves that
its double coset indices are unchanged by the group automorphism.
Thus `exists_cosets` supplies conjugated normalizer representatives and
the required double coset relations. Compatibility of the normalizer action
with the affine Weyl action puts the conjugated lifts of reflections fixing
$x$ in the given compact subgroup. The normalized operators therefore satisfy
the wall relation on its averaging idempotent by `Cosets.fixing`.
`Sector.data` now applies using the multiplication and orthogonality
relations for the chamber operators.
