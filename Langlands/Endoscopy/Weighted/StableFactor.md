# An absolute coefficient on a fixed matching class

Waldspurger, *À propos du lemme fondamental pondéré tordu*, §5.4 (5),
uses a group transfer factor at the point $\varphi(y,X)$ and a weight
at $a\in A_X$. Here the torus coordinates and the endoscopic point are
fixed throughout one stable class. The coefficient uses the absolute
product of Mœglin–Waldspurger, vol. 1, I.6.3, without the discriminant.

Given the base pinning and an `OrbitEmbedding`, `pinAt` applies
`PinnedTorus.conjugate` to the image of a geometric Lie transporter.
The cocycle is the image of its stabilizer cocycle, so the differential
kills it. `pinAt_point` identifies the new adjoint point. In particular
the construction needs only one pinning for the whole stable orbit.

`coefficient` takes the rational twisted point and the corresponding
geometric Lie coordinate as separate arguments. On the rational locus
of the specified stable orbit it evaluates `mwAbsoluteAt` using a
transporter chosen from the orbit membership. Outside that locus it
returns zero. `coefficient_ne_zero` characterizes its support, which can
supply the nonvanishing condition of `RegularSummands` for representatives
on this class. The compatibility of the two arguments with an exponential
diagram is a separate geometric condition.

Suppose the restriction of the twisted pairing gives the Lie character.
`coefficient_eq` applies the pinned comparison using the chosen
transporter and the value of the Lie factor there. It permits a left
multiplier in the kernel of the extended group character.
`coefficient_smul` then equates the coefficient with evaluation using
any other transporter to the same point.

`coefficient_refinement` applies `compare_refinement` on the support and
uses equivariance of the Lie factor for the vanishing case. For a
character equal to the right conjugation weight it obtains the same
scalar at every index. The Lie point `scOrbitPoint` uses the inverse of
`scOrbitTransporter`, so this is exactly the point $a^{-1}X_{\rm sc}a$
of the integral in (5).
