# The refined expansion and its average

`DescentRefinementStatement` gives the change of indices in
Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*,
vol. 2, VII.5.1, pp. 812–814. It concerns the right hand side of
VII.3.3, `Parameters.expansion`, at one parameter \(X\).

`Expansion.Index` lists the terms of the given endoscopic family with
one additional principal term precisely in the quasi-split inner case.
For a listed term the map `weighted` includes `mwCoefficient`, transfer
and the dual of the chosen lift. For the principal term the map is the
identity, the parameter map is the identity and the outer group is trivial.
`values` uses the auxiliary descended distributions of VII.3.3 throughout.

`Torus` records the Weyl action on a finite set of torus classes, the
forgetful map onto the list and the stabilizer sequence of p. 812. The
kernel has the cardinality of the corresponding endoscopic Weyl group.
Each raw pair map is expressed in the coordinates of the chosen occurrence
of its underlying datum. Compatibility specifies the induced map on stable
parameters. The transport of coordinates and the stabilizer sequence are
geometric inputs.

The first conclusion counts the torus classes over each datum. The second
computes the total over normalized target pairs for each torus class.
In `summand` the order of the outer group multiplies the weighted transfer
of the sum in `DescentMarking`. In particular each source pair contributes
the two additional factors \(|W_{G'}(\mu')|\) and
\(|\operatorname{Fix}_{G'}(\mu',\omega')|\) of (5). `refined` divides the
sum by the two corresponding target orders, as in (6).

The last conclusions identify the original expansion with the average of
`refined` over the normalized pairs above \(X\), and deduce equality at
\(X\) from the proposition on p. 814 for those individual pairs. The
statement assumes the chamber and marking results, local constancy of the
Weyl actions and finite support of the descended distributions in the
indicated parameter fibres. Proving the proposition for individual pairs
requires the further descent argument.
