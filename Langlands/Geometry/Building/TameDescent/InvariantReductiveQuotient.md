# Descending automorphisms to a quotient by the unipotent radical

`InvariantReductiveQuotientStatement` gives an action on a represented
quasi-compact fppf quotient by the unipotent radical of a group over a
field. It requires an action on the source by group-scheme automorphisms.

Every source automorphism sends the unipotent radical to itself by its
characterization and uniqueness. Its composite with the quotient map
therefore kills the kernel. Faithfully flat quasi-compact homomorphism
descent gives the induced map. Uniqueness proves the action relations
and shows that the map for each inverse is an inverse.

This construction gives the residue quotient action used in
Kaletha–Prasad, *Bruhat–Tits Theory: A New Approach* (2023), §§12.2.3–12.2.5.

The descended automorphisms and equivariance identity are the two fields of `QuotientAutAction`, supplied by `IsUnipotentRadical.nonempty_quotientAutAction`. [Actions on characteristic subgroups and quotients](../../../GroupScheme/Rational/CharacteristicActions.md)
