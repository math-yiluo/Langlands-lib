# Exponentiation of the two adjacent torus coordinates

The logarithmic pairing in the relative normalization calculation motivated by Mœglin–Waldspurger I.6.3 (13), p. 164, involves maps from logarithmic to complex tori. This module gives a criterion for the simultaneous maps on adjacent pairs. It works for a general scalar homomorphism $w$ between commutative groups.

`AbsoluteTorus.ScalarMap` requires compatibility of a map of torus complexes with evaluation of each absolute coroot in degree zero and of each absolute root in degree one. The two systems have the same root datum. `root_ext` uses induction on the integral span of the roots to show that these roots distinguish adjoint coordinates.

With covers on both systems, `projection` first reduces compatibility of the two projections to the coroot generators of the source. Evaluating on any root of the target gives the Cartan power identity by multiplicativity of $w$. The adjoint separation result then proves the projection square.

For either leg of every adjacent pair, `chars` commutes with $w$ coordinate by coordinate. `cochars` commutes with $w$ by mapping a finite product of coroot evaluations. Together with the projection square these identities prove both `Adjacent.Map` statements, `ScalarMap.sc` in degree zero and `ScalarMap.ad` in degree one. The same scalar map acts on every component of the tuples in both degrees.
