# Descent of a Blattner model through a compact Cartan cover

`blattnerModelDescent` proves `BlattnerModelDescentStatement`, the algebraic
version of the covering argument in Knapp (1986), Theorem 9.20, printed
pp. 310–311. The two groups are connected and the parameters on their compact
Cartans are regular Harish-Chandra parameters related by pullback.

1. `kernel_fixes_blattnerModel` finds a nonzero vector upstairs at the pullback
   of the integral bottom weight downstairs. Each central kernel element fixes
   this vector by exponentiation on the compact Cartan. Its fixed space is a
   submodule, hence is the entire irreducible model.
2. `descendModule` keeps the vector space, takes the compact action through
   lifts, and pulls the Lie action back by the inverse complexified differential.
   The module comparison gives irreducibility, admissibility and unitarizability.
   The identity linear equivalence intertwines the compact actions because any
   two lifts act identically.
3. `strictCoinvariants_descend` lifts each minimal parabolic and transports its
   chamber and half sum. The same functional on the common space satisfies the
   upstairs hypotheses at the pulled back weight, yielding the strict inequality.
4. `spectrum_descend` identifies the highest spaces and transports their
   multiplicity formula by bijections on compact Weyl groups and root partitions.
   The support above the bottom weight guarantees integrality downstairs for
   every nonzero highest space.
5. Compose the upstairs central character with `inverseCenterEquiv`.
   `parameter_center_descend` transports its highest weight witness, and
   `scalar_descend` verifies its scalar action on the descended module.
