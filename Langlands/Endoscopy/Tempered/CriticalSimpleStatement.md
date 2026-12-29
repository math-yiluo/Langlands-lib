# The centre hypotheses for a simple twisted datum

`CriticalSimpleStatement` is a criterion for the input `SimpleTwist`
of `Stabilization.StandardModel.CriticalCoefficients`. It applies to the
simple terms used in the comparisons of Arthur §6.4, pp. 330–332, and
Mok §7.4, pp. 201–204.

Fix a twisted matrix L-group \(L\), an endoscopic datum \(D\) and
`Coefficient.GlobalData` for \(D\) over a number field. Assume
`ClassicalGLTwist L`, the inclusion of the centre of the endoscopic
dual in the ambient dual centre, and finiteness of `D.Out`. Then the
given global data satisfy `StandardModel.SimpleTwist`. In particular
the fixed endoscopic centre lies in the fixed ambient centre, and the
two quotients of the absolute Galois group by the kernels of its
actions on the respective character modules are cyclic.

The criterion comes from the two alternatives in `ClassicalGLTwist`.
There are lifts centralizing the ambient dual above a subgroup of
index one or two. On either centre this suffices to control the action
on its entire character module, since complex characters separate points
and the projection to the absolute Galois group is dense. The full
centre inclusion is an explicit hypothesis and can be checked, for
example, by the product calculation of `CriticalSwapStatement` in the
unitary case.
