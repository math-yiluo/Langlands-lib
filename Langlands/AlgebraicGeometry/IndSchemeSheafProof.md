# Fpqc descent by passage to a common stage

`Langlands.indSchemeSheaf` proves `IndSchemeSheafStatement`. By the
criterion for a coverage it suffices to glue compatible sections for
finite families of flat maps jointly surjective on affine spectra.
Such a family is a quasi-compact cover of schemes since every map in
it is quasi-compact and the family is finite. Subcanonicity of the
scheme fpqc topology makes the family effective epimorphic.

For a compatible family of sections, exhaustion gives a stage for
each member. The finite set of indices has an upper bound, also when
the family is empty. By successive applications of compatibility with
the transition maps, all the sections lift to morphisms into the
same stage. They agree on the affine pullbacks by naturality and
injectivity of the map from the stage to the functor. The universal
property of the pullbacks gives agreement on all scheme overlaps.
Effective epimorphy now glues the underlying maps of schemes and
ensures that the resulting map respects the structure map to the base.
Its image in the functor restricts to the specified sections.

For uniqueness, lift any two global sections to the larger of their
two stages. Local equality in the functor gives local equality of
these morphisms by injectivity. Joint epimorphy gives equality before
restriction, hence equality of the sections.
