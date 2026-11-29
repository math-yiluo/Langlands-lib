# Sections on an affinoid chart net

`ChartSections` forms the algebra of tuples in the original
affinoid algebras satisfying every nested-chart restriction.
A greatest chart recovers its whole algebra by evaluation.
The inverse takes all bounded restrictions of one element.

`chartSectionFunctor` gives the contravariant pullback for
compatible strong morphisms. On a source chart, choose any
admissible target chart and use the map supplied by the
strong morphism. Another choice gives the same section
after the finite cover obtained by pulling back common target
subcharts. Algebraic separation in the source affinoid algebra
gives equality of the two pullbacks. The restriction and
composition equations of strong morphisms then give
compatibility, identity and composition of section pullbacks.

The chart and strong-morphism data come from V. G. Berkovich,
*Étale cohomology for non-Archimedean analytic spaces* (1993),
Definitions 1.2.3 and 1.2.7, printed pp. 16 and 18 (PDF pp. 13 and 15).
The compatible tuples use the structure-sheaf description in
§1.3, printed pp. 24–25 (PDF pp. 21–22), with the finite
equalizer construction following Lemma 1.2.12, printed pp. 20–21
(PDF pp. 17–18).
