# The virtual twisted GL distribution for the swapped parameter

`PacketTable.GLComparison D s H` relates the principal data of the two
keys of `s : B.Swap x` to a common cut complex on GL of degree `x.G.degree`.
Both group identifications must preserve the twist. The input identification
is an equivalence of representations carrying the old operator to the action
on the input of the complex. A quasicuspidal support is specified. The
irreducibility of the input follows from that of the old principal datum.

`Y.cuts` is the sum over reflection-stable cuts on tests at `x`. The test is
pulled back along the target identification, and the given Haar measure is
transported along its inverse. The coefficient is $(-1)$ to the number of
reflection orbits in the cut. The operator inside each twisted trace is the
unsigned diagonal block. `Y.euler_eq_cuts` identifies this sum with the
alternating trace through the support degree $k$ using `GLComplex.trace_cuts`.

The comparison `Y.Detects β` requires an intertwiner $t$ from the terminal
quotient to the new principal representation. Write $q$ for the composite
with the quotient projection, $S$ for the signed action in degree $k$, and
$A$ for the new extension. The requirement on one vector is

$$q(v)\ne 0,\qquad q(Sv)=(-1)^k\beta A(q(v)).$$

In `Y.normalized`, the first condition makes $t$ nonzero. Irreducibility of
both representations makes it bijective. The resolution and the second
condition then give the normalized trace formula through `normalized_euler`
for the packet sign $\beta$. This deduction for AGIKMS §§4.1 and 5.4 leaves
the construction of $t$ and the scalar comparison as hypotheses. The
transfer comparison can use `Y.cuts` independently of those hypotheses.
