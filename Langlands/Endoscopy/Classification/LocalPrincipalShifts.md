# Small central shifts of principal Levi rows

`PacketTable.GLComparison.PrincipalShiftsStatement` is a reduction for the
coset comparison in `LocalPrincipalCosets`. It allows different regularity
conditions in the Jacquet and induction arguments for Xu's (A.2).
A Levi element whose deep central translate is regular in the ambient
group may itself be singular in that group. The induction argument by
restriction of ambient rows can require ambient regularity before translation.

For a central element $z$ of a Levi $M$, `Orbit.Shift` relates the points
$m$ and $zm$ with the same discriminant multiplier and orbit measure.
Indeed, $g^{-1}zm\tau(g)=z(g^{-1}m\tau(g))$, so the two twisted centralizers
are equal. The heterogeneous equality in the definition requires equality
of the measured data after this identification, including the quotient
measure. `Row.Shift` uses one central element on each side and bijections
of the finite sets of representatives. It requires the absolute transfer
factors to agree under the source bijection.

For a set of rows $T$, `Row.enlarge T` contains precisely the rows that
can be shifted into $T$ with the central elements inside any two prescribed
open subgroups of the respective Levi groups. The identity shifts include
$T$ itself. `PrincipalData.enlarge` applies this construction to each Levi
row set and leaves the ambient rows and parabolic data unchanged.

The statement says that `A.enlarge.CosetDescent` implies `A.CosetDescent`.
The reason is that the mass-one tests on $Uh$ used in the base of the
coset comparison are left $U$-invariant for **every** $h$. Use the two
preimage levels for the shifts, one pair of shifts per listed Levi row.
The twisted conjugation identity above then gives identical integrands on
the identified quotients. Reindex the finite sums by the two bijections
and compose the map to ambient source representatives with the inverse
source bijection. The factors and the scalar law in the comparison are
unchanged. No perturbation of a deep central power is needed.

This is an internal consequence of the definitions of the coset tests
in `Langlands.Representation.Jacquet.DeepCosets` and the orbital data in
`LocalPrincipalTerms`. The application is motivated by B. Xu, *On Mœglin's
parametrization of Arthur packets for p-adic quasisplit Sp(N) and SO(N)*,
Appendix A, (A.2), and the corresponding central elements in Xu's
arXiv:1504.08364, Appendix C. Existence of the shifts for a specified Levi
locus and the comparison on that locus are separate geometric questions.
