# Anisotropic maximal tori over number fields

`NumberFieldAnisotropicMaximalTorusStatement` asserts that every
semisimple simply connected group $G$ over a number field $F$ has a
maximal $F$-torus $T$ with no nontrivial $F$-split subtorus. The
hypothesis `IsSimplyConnected G` includes semisimplicity.

This is an arithmetic ingredient for choosing a torus in the simply
connected cover of the derived subgroup of a stable centralizer.
It is a consequence of three results in the Library. By
`almostAllPlacesQuasiSplit` one can choose a finite place where $G$
is quasi-split. The local elliptic torus of `localEllipticTorus` is
anisotropic there because the group is simply connected. The open
sets of `Lie.exists_open_identityComponent_elementCentralizer_conjugate`
allow approximation of this torus by the connected centralizer of a
rational Lie algebra element. Any split subtorus over $F$ would
remain split after completion at the chosen place.
