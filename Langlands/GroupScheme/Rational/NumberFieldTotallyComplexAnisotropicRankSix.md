# Anisotropic factors of rank at most six over totally complex number fields

`NumberFieldTotallyComplexAnisotropicRankSixStatement` assumes isotropy for
trialitarian simply connected D₄ over totally complex number fields. Under this
assumption, any simply connected absolutely almost-simple anisotropic group
over such a field with absolute rank at most six and Cartan matrix outside
type A has Cartan matrix E₆. The claim concerns the absolute Cartan entries of
the supplied `TitsIndexData`.

The statement is the rank-six classification step in the cubic splitting
argument for E₇ of Platonov and Rapinchuk, *Algebraic Groups and Number Theory*
(1994), §6.8, printed p. 382, using the lower-rank isotropy results in Theorem
6.26, printed pp. 352–356. The F₄ step uses the long-root subgroup described
on printed p. 371. The registered source is
`platonov-rapinchuk-1994-algebraic-groups-number-theory`
(SHA-256 `c333b953ca0ace6306663f648cd853a75da55023bf873e0ef2688d997216717f`).

`numberFieldTotallyComplexAnisotropicRankSix` applies the actual Cartan
classification. The rank bound rules out E₇ and E₈. In types B and C the
quadratic isotropy lemmas contradict anisotropy, and in G₂ the split rank is
two. In D₄ a fixed leaf allows the classical D isotropy theorem after
renumbering, while a mover for every leaf gives the trialitarian hypothesis.
In higher D the star action fixes the nonfork vertices, so the classical
theorem applies. A hypothetical anisotropic F₄ would have an anisotropic
simply connected D₄ subgroup given by the long roots relative to the maximal
torus of the supplied index. The D₄ argument excludes this case as well.
