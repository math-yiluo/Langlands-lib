# Evaluation charts for the cameral torus

Ngô, *Le lemme fondamental pour les algèbres de Lie*, Publ. Math. IHÉS
111 (2010), p. 13, constructs the torus for a regular semisimple parameter
as the contracted product in (1.4.2). The pointed description of §1.4.4
uses the Weyl group together with the group of outer automorphisms. The
ambient toral cover is the twist of §1.3.3, p. 11.

In `Langlands.Ngo.ToralTwist`, let `A` be the twisted toral cover on `S`,
`W` its twisted Weyl group with action, and `c` a parameter over `r : B ⟶ S`.
For a test scheme `T` over `B`, `parameter c T` is the composite parameter
on `T`, and `LiftOver c T` is the type of its lifts through `A.cover`.
`restrictLift` pulls a lift back along a morphism of tests.

`CameralTorus W c` specifies the contracted product by evaluation. It has a
commutative group scheme over `B`, étale locally a split torus. Given a
frame $s$ of the outer torsor and a lift $x$ on `T`, evaluation identifies
its group of `T`-points with
$$
  \operatorname{Hom}(X,\Gamma(T,\mathcal O_T)^\times).
$$
Here $X$ is the full character lattice. These identifications commute with
restriction, using pullback of units. For $q=(w,d)$ in the semidirect
product, the right translation of a pair uses $sd$ and the lift $w^{-1}x$
computed in the original frame by `Weyl.moveLift`. Thus a point $y$ has
coordinates satisfying
$$
 \operatorname{ev}_{sd,w^{-1}x}(y)(\chi)
   = \operatorname{ev}_{s,x}(y)((w\,a(d))\chi).
$$
Indeed the split torus coordinate changes by the inverse action when the
trivializing pair is translated on the right. Its evaluation on a character
therefore uses the forward action on characters, given by `weylLift a q`.
The formula in `change` uses constant labels on each test.

`CameralTorus.compare` identifies two such groups of points by composing
one evaluation with the inverse of the other. Applying the second
evaluation cancels that inverse. Using this cancellation and the transition
formula in both groups proves independence under simultaneous translation
by a constant label. The same argument with the restriction formula proves
naturality of the comparison.

`Langlands.Ngo.CameralTorusStatement` states existence of such a realization
for every parameter whose inverse image of `A.regular` is the whole base.
It assumes a field satisfying `GoodCharacteristic` for a finite reduced
based root datum on finite free lattices, and allows any discrete group
acting on the datum and any further base `B`. This is the chart formulation
of (1.4.2) with the outer action generalized through the specified action on
the datum. The comparison with a Lie centralizer in Lemma 1.4.3 is separate.
