# The standard modules and the two marked occurrences

These comparisons apply the standard module assumptions of `StarInitialRows` to the realization from Definition 6.4.1 of Atobe–Gan–Ichino–Kaletha–Mínguez–Shin, arXiv:2410.13504v3. On the inducing side the proof transports the ordinary tempered representation across the specified equality of groups. On the ambient side the head of the chosen induction supplies its standard module. The same head and the antitone enumeration of its factors give the ordered embedding from `PullAt`.

`dualCode` identifies the inducing class using the assignment of the swapped packet. Injectivity of the group index identifies the groups, after which the assignment gives the equality of the transported representation labels. `JacquetAmbient.initial` keeps the ambient assignment, quotient generators and weight comparisons, and uses the two inverses of the presentation equivalence to evaluate the Weil names at the kept and inserted blocks.
