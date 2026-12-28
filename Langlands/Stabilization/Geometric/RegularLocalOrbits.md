# Strongly regular arguments at finite places

The local factors in Arthur, *A stable trace formula III*, §3,
pp. 39–41, use orbital integrals on Levi components. This module
supplies the measure and convergence data of `FinitePlaceOrbit` for
every strongly regular argument over a finite completion.

The full scheme centralizer of a strongly regular point is a torus.
Since the point itself belongs to that torus, any element centralizing
the torus centralizes the point. The converse inclusion follows from
commutativity. This argument on all test schemes proves that the torus
is self-centralizing, hence maximal. The point is fixed under its
conjugation action. Over a nonarchimedean local field of characteristic
zero, `isClosed_range_act_of_torus` now proves closedness of the rational
orbit. Inverting the conjugating element gives the orbit convention of
`twistedOrbitFunction`.

At any place of the number field the point centralizer is commutative
on rational points. The ambient group is unimodular by localization
of a global component and the adjoint determinant calculation in
`LeviHeightHaar`. Haar measures on these two groups thus give a
compatible measure on the left quotient. `regular_measure` records
existence of a nonzero regular right invariant quotient measure.

At a finite place `measuredFinite` takes any such quotient measure.
The closed orbit theorem for the quotient identifies the integrand
with the restriction of a Schwartz–Bruhat function to a closed orbit,
so it is continuous with compact support and integrable. The existing
height slice lemma `FinitePlaceOrbit.integrable_ac` consequently applies
to almost compact tests as well. No compatibility between different
choices of measures is asserted here.
