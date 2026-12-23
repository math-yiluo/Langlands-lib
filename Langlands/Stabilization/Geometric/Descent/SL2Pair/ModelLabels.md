# Jordan labels on the quarter-turn slice

Consider the [slice](ModelSlice.md) with trivial central data and the
ordinary bases $D,E$ of [ModelGerms](ModelGerms.md), for $S$ containing
the essential places. This is the rational specialization of the
[Jordan label construction](../JordanLabels.md) for Arthur, *A stable
trace formula II*, §1, pp. 11–14. The regular comparison uses §4,
pp. 55–56 and the ratios of *A stable trace formula I*, §1, (1.4), (1.6).

The pair defines an ordinary label `quarterTurnLabel` in its own block.
Indeed its orbital distribution has semisimple class represented by the
quarter turn. Projecting that class gives the localization of the rational
quarter turn, hence `quarterTurnFibre` is an element of the outer index
set of (1.4). Other rational lifts are allowed.

Assume conjugation compatibility of the model unipotent coordinates.
Connectedness of each local centralizer makes every rational component
orbit a singleton (`model_invariantOrbit`). The corresponding normalized
average is the unipotent basis form itself (`model_invariantAverage`).
Given ordinary germ transport $R$ and `BasisOn` for the ambient block,
`modelLabelsEquiv` composes the bijection onto the singleton orbits with
`ordinaryLabelsEquiv`. It applies to the whole space of unipotent labels
on the component. Its ordinary forms are the transported forms and agree
with the unipotent coordinates on matching tests.

By linear independence in the ambient block, equality of labels is
equivalent to equality of their linear forms. Thus `modelLabelsEquiv_shear_iff`
says the shear corresponds to the pair exactly when the two singular
integrals satisfy `OrbitalRatios.Normalized` at the quotient of their
lift ratios. Under this analytic assumption `modelLabelsEquiv_preimage`
computes the inverse image of the pair as the model shear.
