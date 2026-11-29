# Chart sections under saturation

The saturation equivalence sends a section of the enlarged
atlas to its original chart components. The chosen algebra of
an original chart in the enlargement is the original algebra,
and the bounded restrictions between these charts are preserved.

Conversely, for each chart of the enlargement, restrict the
section of its parent chart through the full domain's structural
map. For nested domains the full bounded restriction satisfies
the chart-change equation on their parent charts. Compatibility
of the original section therefore gives compatibility of the
enlarged section. Restriction recovers each original component.
Every enlarged chart lies in an original parent, which proves
that restriction is injective.

This equivalence commutes with the original chart pullbacks of
compatible strong maps. Saturated quasi-isomorphisms induce
algebra isomorphisms on sections, so the naturality square gives
the same property for every original compatible quasi-isomorphism.
`CompatibleAtlasPresentation.localizedChartSectionFunctor` is the
resulting contravariant functor on the compatible analytic localization.

The saturated atlas is the enlargement of the original atlas by
the affinoid domains contained in a single original chart, with
its canonical bounded restrictions. This enlargement, with a
chosen original parent chart for each new chart, is that of
V. G. Berkovich, *Étale cohomology for non-Archimedean analytic
spaces* (1993), Proposition 1.2.6 and its proof, printed
pp. 17–18 (PDF pp. 14–15). It is not the maximal atlas of
Proposition 1.2.13, printed p. 21, which Berkovich constructs
afterwards from special coverings: its charts are certain finite
unions of charts of the enlargement, and such a union need not
lie in a single original chart.
The category inverts the quasi-isomorphisms of Definition 1.2.9,
printed p. 19 (PDF p. 16). The section equivalence and the
descended functor are derived from these constructions.
