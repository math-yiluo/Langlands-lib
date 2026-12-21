# Twisted orbital integrals in two packet coordinates

The proof of Theorem 5.4.1 in Atobe–Gan–Ichino–Kaletha–Mínguez–Shin,
*Local intertwining relations and co-tempered A-packets*, §5.4, uses
matching orbital integrals on the twisted general linear group and the
connected classical group. For an application in which two keys for the
parameter swap use different coordinates on the twisted group, the Haar
normalization and the individual orbital integrals must agree under the
coordinate change. This module supplies that change of variables.

`PrincipalCuts.Calibrated e μ ν` asks for a compact set with nonempty
interior whose volume agrees with that of its preimage. For a topological
group isomorphism and Haar measures with second countable receiving group,
`Calibrated.map_eq` applies uniqueness of Haar measure normalized at this
compact set. `PacketTable.GLTransport.sameHaar` uses it for the change of
coordinates from the output group to the input group of the cut complex.

`PrincipalCuts.SameOrbit` allows the receiving representative to be a twisted
conjugate of the transported point. It asks for the same volume comparison
on its centralizer, using the composite of the restricted isomorphism and
conjugation. Given equality of the ambient measures under transport,
`SameOrbit.integral` identifies the orbital integral of a test with the
orbital integral of its pullback. The twisting character in the integrand
is trivial, while the group automorphism may be nontrivial.

On a quotient representative the integrand is $f(x^{-1}\delta\theta(x))$,
which identifies the torsor convention with the twisted group convention.
The proof pushes the compatible measures forward under the isomorphism and
then under conjugation. The centralizer volume comparison determines the
new subgroup measure. `IsCompatible.smul_eq_smul` with both scalars equal
to one then identifies the quotient measures. Two changes of variables in
the integral give the result. Discriminants, transfer factors and the list
of rational orbits in a matching equation are separate data.
