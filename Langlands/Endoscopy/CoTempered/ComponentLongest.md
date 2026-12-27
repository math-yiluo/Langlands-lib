# Direct models for the longest pieces of a stable Euler sum

This is an internal construction for the single-piece comparison in AGIKMS,
*Local intertwining relations and co-tempered A-packets of classical groups*,
arXiv:2410.13504v3, Appendix B, especially Proposition B.3.2(2a) and
§§B.4–B.5. It makes the longest-representative part of the family in
`ComponentEuler.FilteredTerms` explicit.

## Representation and outside operator

Use an induction chart $I$ with a splitting $S$. For a chart coming from an
actual parabolic, `parabolicSplitting` uses inclusion of the connected Levi.
For each stable removed set $t$ of the Levi, `InductionChart.longestPiece`
is smooth induction on the refinement of the opposite parabolic by the
Levi parabolic of $t$. Its coefficient is the normalized coefficient of
the Levi complex term, twisted by the outer normalizing character and
inflated along the restricted projection, as in `ComponentStages`.

The term is admissible by `termAdmissible` and the degree hypothesis in
`ExactTerminal`. Twisting and pullback along the continuous open surjection
preserve admissibility. Compactness of the outer quotient gives admissibility
after induction. Transport across `flatten` therefore gives an admissible
representation on the direct function space.

The operator is the conjugate by `flatten` of the induced twisted operator.
Its value on a direct function at $x$ is

$$
  B_t(f(\epsilon x\epsilon)),\qquad B_t([v])=[\pi'(\epsilon')v],
$$

where $\pi'$ acts on the full Levi input. `longestPiece_eval` follows from
`flatten_eval` and `termTransport_eval` at the inner identity. This operator
uses the unsigned action. Orientation is accounted for in the Euler sum.

## Indexing and consequence

The folded Levi roots are identified with the retained subset $J$ of the
ambient folded roots. For a set $b$ of ambient folded roots, `removed`
selects a Levi root precisely when the label of the lesser member of its
orbit is absent from $b$. Involutivity shows that this set is stable.
For stable $t$, applying `removed` to the image in $J$ of its retained
roots recovers $t$ by `removed_retained`.

`withLongest` uses these induced pieces at the longest representative and
supplied pieces elsewhere. `inducedModels_withLongest` proves the model
conditions as soon as the assigned inducing coefficient matches. In the
subgroup chart that condition follows from `matches_of_ind_equiv` under
its unimodularity and full equivalence hypotheses. `geometricTerms_withLongest`
combines the resulting model conditions with the filtration and simultaneous
test transfer. It takes Haar measures on the ambient and Levi identity
subgroups. The Levi measure must be the restriction of the full Levi Haar
measure and must also be right invariant for the transfer of tests.
The filtration, including identification of its fixed graded
representations and their operators with this family, is a hypothesis.
