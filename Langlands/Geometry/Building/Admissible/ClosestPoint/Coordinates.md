# Enlarged apartment coordinates for compatible tori

The enlarged translation associated to a real cocharacter of a maximal
split torus has a reduced displacement and a central displacement. The
first is its class modulo the root annihilator. The second pairs the
cocharacter with the restriction of each rational character of the ambient
group.

`enlargedTranslation_surjective` first lifts a reduced displacement
through the quotient map. It then corrects the central displacement by
a cocharacter of the split component. The split component factors through
the maximal split torus, and rational characters restrict to a full-rank
lattice of characters of the split component. This gives every required
central correction after extension to the reals. All roots restrict to
zero there, so the correction preserves the reduced displacement.

`cocharacterNormalizer_smul_enlargedApartment` evaluates an integral
cocharacter $\nu$ at a field unit $t$. The resulting rational point acts
by the enlarged translation associated with
$-\operatorname{ord}(t)\otimes\nu$. The reduced equality uses the
translation action of the centralizer. The central equality follows
by evaluating each rational character on the cocharacter point. For a
unit of order $-1$, the induced translation is the unit lattice step.

`IsChartTorusMap.map_cocharacterNormalizer` transports the evaluated
cocharacter through the compatibility square of the two conjugated tori.
`IsChartTorusMap.smul_reduced_chart_step` gives its action on the reduced
target chart. More generally, `IsChartTorusMap.smul_chart_eq_of_fst`
promotes a reduced chart relation to an enlarged relation when the
corresponding relation holds in the enlarged source. The central-coordinate
equation follows by restricting each target character to the source torus
and using invariance of rational characters under inner conjugation.

The formulas use Kaletha–Prasad, *Bruhat–Tits Theory: A New Approach*
(2023), §4.3.5 for the enlarged action and Definition 14.5.1 with
Remark 14.5.2 for the chart compatibility conditions.
