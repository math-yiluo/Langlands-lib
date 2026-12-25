# Linearity of the stable global weighted character

`globalStable` proves `GlobalStableStatement` for the expansion of
Mœglin–Waldspurger X.4.9 (2), using the height integrals of X.4.7 (1).
The convergence assumptions concern both levels of integration.

For each summand of `StableInduction.eval`, the row at a fixed height is a
linear form on the stable orbital quotient. Integrability permits addition
through the height integral, and scalar multiplication commutes with
integration. Multiplying by the splitting factor and the spectral
coefficient and adding the finite family gives `induction_linear`.

At each intermediate Levi and lift, apply this result almost everywhere in
the outer parameter. Distribute the stable weight and use almost everywhere
congruence of the integral. Outer integrability permits addition through
this second integral. Summing over lifts and Levis proves linearity.
Finally `orbitalQuotient` identifies the classes of two tests whose stable
orbital integrals agree, so the global values on those classes agree.
