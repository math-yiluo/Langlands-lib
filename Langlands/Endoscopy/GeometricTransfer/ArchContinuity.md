# Continuity from regular orbital evaluations

`ArchOrbital.TestStages` consists of countably many Fréchet spaces with
continuous complex linear maps whose images cover the test space. Each
regular orbital integral must be continuous on each stage. Projecting the
maps to the orbital quotient gives another cover, `quotient`.

For a linear map from a Fréchet space into this quotient,
`continuous_of_eval` proves continuity as soon as its evaluations on a
separating set of regular indices are continuous. Moreover, all values
have representatives in one fixed test stage. This follows from
`FrechetStages.continuous_of_coordinates` applied to the projected cover.
`continuous_of_all` uses the fact that all orbital evaluations together
separate points by the definition of the quotient.

For a matching system, `continuous_row` writes each matching row as a
finite sum of continuous functions on a source test stage, with constant
complex coefficients. When the selected target indices determine the
target class, `transfer_stage` applies the preceding criterion to the
transfer of this stage. The common target test stage may depend on the
source stage.

`FinalTo` expresses the inductive limit criterion for linear maps on the
raw source tests with values in a specified space. Under this hypothesis
for the target quotient, `continuous_transfer` passes from stagewise
continuity to continuity on raw tests and then through the quotient map.
`unique_continuous_transfer` also assumes existence of matches and uses
algebraic transfer descent for existence and uniqueness.

This is a derived argument for the quotient topology in
Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*, vol. 1,
I.5.2(1), pp. 120–121. The Fréchet covers, continuity of the individual
orbital integrals on them and the indicated inductive limit criterion are
hypotheses here.
