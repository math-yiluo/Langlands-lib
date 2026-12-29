# Extending coordinates to the quotient torus

The two coordinates of the refined point in Kaletha, *Global rigid inner
forms and multiplicities of discrete automorphic representations*, §4.2,
are evaluated on cocharacters of the quotient torus. This module gives an
integrality criterion for extending the coordinate maps from the original
torus.

For compatible maximal tori of a valid finite central quotient over a
field of characteristic zero, the geometric lattice map \(q:S\to T\)
is injective by finiteness of the restriction. `lattice_multiple` proves
that one positive integer \(n\) satisfies \(nT\subseteq q(S)\).
First lift the multiple on the algebraic fundamental groups by
`reductive_common_multiple`. The difference on cocharacters belongs to
the target coroot image. `PlusDescent.lift_coroot` lifts that difference
integrally. Taking the absolute value gives the positive multiple.

For a map \(f:S\to B\) to a torsion-free group, `Integral q f` says that
whenever \(q(x)\) is divisible by a positive integer, \(f(x)\) is
divisible by that same integer. This is necessary for an extension to
\(T\). Under the injectivity and common multiple hypotheses it is also
sufficient. For each \(y\) choose \(x\) with \(q(x)=ny\) and define
\(g(y)\) by \(ng(y)=f(x)\). Injectivity of \(q\) and cancellation of \(n\)
in \(B\) prove linearity, the extension identity and uniqueness.

`existsUnique_joint` applies this criterion to the pair of maps on
cocharacters used in `DualTorusLift`, after a comparison of the ordinary
torus lattices. It takes separate divisibility hypotheses for the adjoint
lattice and the torsion-free quotient of the fundamental group.
