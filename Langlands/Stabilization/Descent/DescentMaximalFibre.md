# Multiplicity of the distinguished datum in the refined sum

`DescentMaximalFibreStatement` gives a criterion for counting the
distinguished term in Mœglin and Waldspurger, *Stabilisation de la
formule des traces tordue*, vol. 2, VII.9.7, pp. 931–932. It uses
the indexing and weights of VII.5.1, pp. 812–814, in the form of
`DescentRefinement.Expansion.Torus` and `Torus.Triple`.

Fix the parent pair `p` and an admissible triple `z`. The hypothesis
`Over K p D₀ z` identifies its endoscopic family member up to global
equivalence with `D₀`. Three additional hypotheses concern this actual
lift. Its connected centralizer has full Weyl group, the child and
parent Weyl groups have equal size as witnessed by an equivalence, and
the raw map over `p.mu` determines the child torus parameter uniquely.
The last condition only concerns the parameter, leaving chamber
normalization to determine the pair. The two chamber statements are
explicit inputs.

`Count` records the separate cardinal factors. In the stabilizer of
the torus representative, the kernel of the map to the outer group
already has the order of the entire parent Weyl group. This accounts
for a singleton orbit and trivial outer group. At that representative
there is only one admissible normalized lift. Its cocycle is trivial,
the group `fix` is a singleton, and the numerator `weight` is the
parent Weyl order. Using distinctness of the family up to equivalence,
`Count.unique` singles out exactly `z` among the triples over `D₀`.

`Projected` tracks `z` through each comparison `C`. At the descended
index `C.π z`, every profile has one row index corresponding to `z`
under `C.rows`. The profile contributions for this triple are summed
as in `Torus.Individual`. Removing `z` removes that whole contribution
once. Other triples at the same descended index, and repeated values
of their row presentations, remain with their original multiplicities.
The criterion gives neither existence of the lift nor uniqueness of
an arbitrary raw representative.
