# Transfer on adelic projected discrete tests

Arthur, *A stable trace formula I*, §4, pp. 61–65, defines global transfer
by orbital matching. The proper terms of §7, (7.11), p. 101, use the
value of a smaller stable form on a transfer. This module constructs the
map needed for that evaluation, conditional on the level comparison and
transfer hypotheses below.

Fix `T : TransferSetup R D.ζ` and `P : TransferData T`. `Restrictions`
identifies the second discrete system's group, central torus and character
with the auxiliary ones. For each place set \(V_i\) in the family, let
\(r_i,u_i\) be the maps given by `Coordinates.Fits.adelic` on all source
components and `Coordinates.Target.Fits.adelic` on the designated target
summand, included by zero on the other components.
They use localization, the joint infinite block, height restriction and
extension by units. For selected strongly regular rows \(J_i\), write
\(N_i\) for the common kernel of the target orbital evaluations on those
rows. The orbital normalizations are those of `P`, with no additional
measure factor. `factors` requires each corresponding source row to vanish
on \(\ker r_i\).

`kernel` is the subspace \(N=\sum_i u_i(N_i)\) of the projected target
space. The quotient map \(q\) kills each such image by construction, so
\((r_i,q\circ u_i)\) satisfies `ProjectedTransfer.Compatible`.
`Valid` requires the local transfer and fundamental lemma hypotheses,
directedness for the two maps under extension by units, and coverage of
all projected source tuples. Then `Family.glue` gives `transferMap` with
\[
 \operatorname{transferMap}(r_i f)=q(u_i g)
 \quad\text{if }\operatorname{IsTransferAt}(P,V_i,f,g).
\]

`representative` uses a linear section of \(q\). `kernel_le_iff` tests
annihilation of \(N\) directly on the level kernels. For such a linear form
\(s\), `eval_match` applies its quotient descent to the displayed equality.
`eval_eq_iff` proves uniqueness of the evaluated transfer by presenting
an arbitrary tuple at a level and choosing a match there. In particular
the value is independent of the linear section. The chosen representative
itself need only have the prescribed quotient class.

This construction does not assert that a particular family of levels
satisfies the comparison hypotheses, that its chosen rows characterize
the full geometric stable quotient, or that a given discrete form kills
\(N\). Those are separate conditions in applying the induction.
