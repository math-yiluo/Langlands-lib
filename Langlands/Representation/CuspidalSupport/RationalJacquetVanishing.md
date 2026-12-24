# Jacquet vanishing on rational points

Let \(F\) be a nonarchimedean local field, \(G\) a connected reductive
group over \(F\), and \(A\) a smooth complex representation of \(G(F)\).
The condition in Henniart–Vignéras, [arXiv:2010.06462v3](https://arxiv.org/abs/2010.06462v3),
§4, Definition 4.1, p. 15, is that
\(A_{U(F)}=0\) for each proper rational parabolic \(P=MU\).
They call this *cuspidality*. Renard, *Représentations des groupes
réductifs p-adiques*, edition of 9 July 2026, VI.2.1, Definition and
Remark 1, p. 137, calls this *supercuspidality* and gives the equivalent
test using proper standard parabolics. This is the sense of
`RepresentedParabolic.IsSupercuspidal` here. The subquotient condition in
Henniart–Vignéras, Definition 4.5, p. 16, is a separate notion.

## The standard test

`Langlands.CuspidalSupport.StandardRationalJacquetVanishing` specializes
`IsCuspidal` to the standard family determined by a maximal split torus
\(i:T\to G\) and a generic cocharacter \(\nu\) of \(T\).
For each proper subset of the simple relative roots it requires the
Jacquet module for that standard parabolic to have subsingleton carrier.
When there are no simple relative roots this quantification is empty.
The test uses the canonical rational point topology. Local compactness
and the nonarchimedean group structure follow from the field and group
hypotheses. `relativeRootSystem` gives the finiteness data for the simple
roots, `standardCocharacter` gives the semidirect product decompositions,
and `isClosed_unipotent_of_isNonarchimedeanLocalField` gives closedness of
the unipotent subgroups. No irreducibility or admissibility is needed.

## Comparison

`Plancherel.ProperRationalJacquetVanishing` quantifies over a parabolic
inclusion \(p:P\to G\) with proper subgroup functor image and a geometric
unipotent radical \(r:U\to P\). It takes the coinvariants of the given
representation for the image of \(U(F)\) in \(G(F)\) with trivial
character. The following arguments identify the three formulations.

* `range_ne_top_iff_not_isIso` compares properness over any field. A
  parabolic inclusion is a closed immersion and hence a monomorphism.
  If its image functor is full, `DynamicContainment.isIso_of_range_eq_top`
  gives an isomorphism on underlying schemes over the field. The two
  forgetful functors reflect isomorphisms. Conversely an inverse lifts
  every point on every test scheme. This tests the whole subgroup
  functor, even though the coinvariants only use rational points.
* `properRationalJacquetVanishing_iff_isSupercuspidal` first applies
  intrinsic vanishing to the radical of each represented Levi
  decomposition. Normalization of the Jacquet action leaves the same
  coinvariant space, definitionally. Conversely choose a maximal split
  torus and generic cocharacter. Vanishing for all represented
  decompositions implies the standard test. The imported
  `Plancherel.properRationalJacquetVanishing_of_isCuspidal` then takes
  an arbitrary supplied radical, finds a Levi and conjugates to a
  proper standard parabolic with that radical transported to its standard
  radical. Translation identifies the two coinvariant spaces. The
  geometric inputs are `parabolicDynamic` and
  `smoothMaximalSplitTorusConjugacy`.
* `properRationalJacquetVanishing_iff_isCuspidal` composes this equivalence
  with `RepresentedParabolic.isSupercuspidal_iff_isCuspidal` for the
  specified \(i,\nu\). Thus the choice of standard family has no effect
  on vanishing.
