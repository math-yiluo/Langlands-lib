# Counting normalized pairs above a stable parameter

`DescentMarkingStatement` gives the change of summation for one torus
representative on p. 813 of Mœglin–Waldspurger, *Stabilisation de la
formule des traces tordue*, vol. 2, VII.5.1(4)–(5). It applies to
distributions and other complex modules.

Write \(B\) for the coordinates of the endoscopic group and \(C\) for
the ambient coordinates. The raw map \(g\) of pairs induces the given
map \(\phi\) of stable parameters. For instance a `Change` of VII.1.7
has maps `onPair` and `onStab`. `Adjusts` retains the torus coordinate
of the raw image and puts its cocycle in the chosen positive system by
left multiplication in the connected centralizer Weyl group. The first
conclusion specifies the unique adjusted pair in its class.

For a normalized pair \(p\) over \(X\), `lifts` consists of the normalized
source pairs \(q\) whose raw images adjust to \(p\). `marked` sums the
coefficient of the class of \(q\) with weight
\(\lvert W_B(\mu_q)\rvert\lvert\operatorname{Fix}_B(q)\rvert\).
Summing over \(p\) gives \(\lvert W_B\rvert\) times the original sum
over \(\phi^{-1}(X)\). This is the form before dividing by the Weyl
order. The target fibre is finite and nonempty, and the lifted sums have
finite support whenever the original sum does.

The premises include the chamber normalization and fibre theorems of
VII.1.1 and VII.5.1, local constancy of both Weyl actions, compatibility
of the two parameter maps and finite support over \(X\). The calculation
is independent of the separate count of torus representatives on p. 812.
