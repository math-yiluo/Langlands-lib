# Transporting a compact orbit mass

This auxiliary measure calculation for AGIKMS, Theorem 6.5.1, p. 114, deals with the choice of scale on the quotient of two unipotent radicals in the integral diagram.

Let an automorphism of the ambient topological group preserve the compact open subgroup \(K\) and carry \(A,B\) to \(A',B'\). The quotient homeomorphism carries the image of \(B\cap K\) in \((A\cap B)\backslash B\) onto its counterpart for \(A',B'\). `orbit_preimage` proves the set equality using representatives and the restricted automorphism of \(B\).

For closed subgroups covered by compact open subgroups, `map_flagVolume` proves that the measures with the same prescribed orbit mass correspond exactly. The zero mass case follows by scaling. For nonzero mass the transported measure is regular and right invariant. The orbit equality gives its mass and shows it is nonzero. The uniqueness result `eq_flagVolume` then identifies it with the target measure. The argument does not specify which mass to use for a given additive character.
