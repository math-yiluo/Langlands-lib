# Fppf descent of rigidified Picard classes

For the rigidification in Ngô, *Le lemme fondamental pour les algèbres de Lie*
(2010), §4.5.6, a frame trivializes a torsor at the marked section. The
following consequence of torsor descent addresses the sheaf of classes
in the setting of Proposition 4.5.7.

`markedParameterTests` gives the curve after each change of parameters, its
map to the coefficient scheme via the given parameter, and the induced mark.
`rigidifiedClasses_isSheaf` assumes that the commutative coefficient group
scheme is affine, flat and locally of finite presentation and that on every
parameter test, sections of the group on the curve are detected by restriction
to the mark. It proves that the presheaf of isomorphism classes of framed
torsors is an fppf sheaf on schemes over the parameter scheme. It does not
require a field parameter or representability of the classes.

The proof first treats a family of marked tests with thin framed groupoids
whose underlying torsor pseudofunctor is an fppf stack. For each covering
family, maps from its members to any scheme glue uniquely by subcanonicity
and continuity of the forgetful functor from the slice.

* Given two global framed objects locally isomorphic, `exists_map` and
  fullness give an underlying arrow which preserves frames locally.
  `preserves_of_cover` projects those equations down to the global torsor
  and uses uniqueness for scheme maps. This proves `separated`.
* Given local framed objects matching up to isomorphism, `Matching.data`
  constructs the underlying descent datum by thinness. Essential surjectivity
  supplies a global torsor and compatible local identifications. The projected
  lifts agree by `Matching.compatible`. `Matching.glueFrame` glues them and
  checks the equation over the global mark locally. The pullback property
  then makes every identification frame-preserving, proving `Matching.effective`.

For the parameter family, `parameterStack_isStack` gives the stack property
and `rigidified_thin_iff` converts the injectivity hypothesis to thinness.
Writing a covering sieve via its family of arrows, the proof chooses one
representative per local class, uses effectiveness to glue, and applies
separatedness to establish uniqueness of the class.
