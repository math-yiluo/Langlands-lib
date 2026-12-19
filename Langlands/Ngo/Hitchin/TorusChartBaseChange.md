# The regular torus chart on a base-changed curve

Ngô, *Le lemme fondamental pour les algèbres de Lie*, §§5.3–5.5,
uses a regular toral lift at the mark, the splitting cover and the
character lattice to describe components over the geometric base.
`TorusChartBaseChangeStatement` isolates the passage of these data to
the geometric curve. The map $q:X'\to X$ may be arbitrary.

Write $C'=C\times_X X'$ and let $p:C'\to C$ be the first projection.
For the pullback of a toral cover $T\to C$, use the inverse image of
the regular open under $p$. `RegularTorusFrame.project` projects a lift
and an outer frame to the original schemes. `RegularTorusChart.pullback`
uses the canonical equivalence between points of the group over $C'$
and points of the original group after composition with $p$. It then
evaluates in the projected frame. This gives a natural chart because
projection of both choices commutes with restriction and the group
point equivalence is natural.

The statement concerns a finite flat surjective cover, étale over the
regular open, with an invariant action simply transitive on regular
lifts over every test scheme. It asserts all these conditions after
base change using `Lie.pullAction`. For every chart satisfying the
Weyl and outer change of frame law, the chart just constructed has that
same law for `DeckSections.pullback`. The semidirect product and its
action on the character lattice are unchanged. The assertion about
the action is expressed on points so that both the group action and
the frame formulas can be compared under the pullback adjunction.
