# Finite étale morphisms over rings of S-integers

For a finite family of morphisms over the ring of \(S\)-integers whose sources
are proper and whose targets are separated and locally of finite type over that
ring, `exists_numberFieldLevelModelFiniteEtale`
assumes that each generic-fibre morphism is étale. It gives a finite superset
\(T\) of \(S\) over whose integer ring every base-changed arrow is finite étale.

The spectrum of the number field maps to the spectrum of the \(S\)-integers by
a flat preimmersion because the number field is its fraction ring. The
field's fractions with algebraic-integer numerators and denominators also
represent it as fractions over the \(S\)-integers. The proper spreading lemma
`exists_open_finiteEtale_of_baseChange` gives one good open for each arrow.
Its hypothesis that the arrow is locally of finite presentation is checked as
follows. Properness gives local finite type of the source structure morphism,
which is the composite of the arrow with the target structure morphism, so the
arrow is locally of finite type. The target is locally noetherian, being locally
of finite type over the noetherian ring of \(S\)-integers, so the arrow is
locally of finite presentation.
Their finite intersection contains the generic point. Choose a basic open
inside the intersection and use `exists_numberFieldSIntegers_isUnit` to invert
its defining element by enlarging \(S\).

`numberFieldLevelModelBaseChangeCompIso` compares two successive base changes
of a model with the direct base change. The comparison preserves the
projection to the original model and is compatible with the corresponding
generic-fibre isomorphisms.

`exists_numberFieldLevelModelFiniteEtaleMorphisms` starts with morphisms
defined only on the generic fibres. It first uses
`exists_numberFieldLevelModelMorphisms` to descend all arrows at once.
The finite étale spreading result then gives a further common enlargement.
The comparison for successive base changes identifies the resulting sources
and targets with the direct base changes of the original models and preserves
the prescribed generic-fibre squares.
