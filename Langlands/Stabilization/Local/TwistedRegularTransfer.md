# The compact transfer sum on regular distributions

`TwistedRegularTransferStatement` concerns the decomposition and
comparison of Mœglin–Waldspurger, *Stabilisation de la formule des
traces tordue*, vol. 2, VIII.3.9(1) and its proposition, p. 969,
and the subtraction in VIII.4.3(1)–(2), pp. 973–974. It retains the
invariant defect before imposing VIII.4.3(1).

Fix a [measured pair](TwistedMeasuredDefect.md) over a nonarchimedean
local field of characteristic zero. Assume the [orbit transport laws](Weighted/OrbitTransportStatement.md)
and the [orbit character laws](Weighted/OrbitCharacterStatement.md).
Work in the given Haar coordinates on the source and the auxiliary
groups. Let \(d\) be a geometric distribution on the Levi carried
by finitely many rational orbits strongly regular in the ambient space.

There is a tuple \(b\) of stable geometric distributions transferring
to \(d\), with all its terms carried over a common finite set of
parameter values of such regular points. The support condition here
uses the inverse images of the labels under the auxiliary parameters.
Identifying these fibres with a geometric regular locus on a target
requires the corresponding regularity property of the parameters.

Use one family \(J\) of [measured auxiliary rows](TwistedMeasuredRows.md)
for all \(d\). For **every** tuple transferring to \(d\) and carried
over finite sets in the specified locus, write \(W_J(b,f)\) for
`C.E.weighted J b f`, the sum of the individual compact endoscopic
integrals. For every compact orbital class \(f\) the identity is

\[
 I^{\mathcal E}(d,f)-I(d,f)
 = W_J(b,f)-{}^c I(d,f)
   +\sum_a d\bigl(\operatorname{component}_a
     (({}^c\theta-{}^c\theta^{\mathcal E})f)\bigr).
\]

Here the ordinary compact row uses `R.top` to transport \(f\).
The component forms have finite support in the affine height even
before evaluation. This formula gives independence of the supported
decomposition. Under VIII.4.3(1) it gives exactly the order of
subtraction in VIII.4.3(2), ordinary compact integral minus endoscopic
compact integral.

If the theta maps agree, the invariant comparison with its two Haar
lines is equivalent to equality of the compact integrals on all these
tuples. Existence of a supported lift for each \(d\) is needed in the
reverse implication. The theta equality is a hypothesis of this
last equivalence, as supplied under the additional analytic conditions
of [conditional comparison](TwistedConditional.md).
