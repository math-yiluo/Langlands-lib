# Inducing parameters at a co-tempered presentation

`StarInducingFieldStatement` isolates the parameter construction for the
one-factor case of AGIKMS, *Local intertwining relations and co-tempered
A-packets of classical groups*, Corollary 6.5.2 and §7.1. It is an auxiliary
consequence of the packet and field coordinates used in this formalization.

Fix a field with its Weil identification, tensor models for a common block
catalog, packet coordinates and a description of the conjugate-dual blocks
on precisely these representatives. Assume the field is the base field in
the untwisted case, and the choice of twist agrees with the family. Supply
an additive character and a measure self-dual for its trace extension.

For a one-factor presentation of a co-tempered parameter whose packet
blocks give its standard parameter, take the indicated inducing factor and
any ordinary parameter in the residual degree. There exist `StarInducing`
data for the same occurrence and place, with the given character, measure
and ordinary parameter. The Deligne length is one. The two tensor
representatives and the associated Weil representation agree with those
of the chosen block. Heterogeneous equalities allow for the field and
dimension indices in `StarFactors`.

Identifying the ordinary parameter with that of a specific representation,
constructing the three representations, and comparing their intertwining
operators are separate steps.
