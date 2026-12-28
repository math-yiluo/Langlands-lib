# A coefficient model of an irreducible unitary Hilbert representation

`ArchimedeanGLFactor.coefficientBlock` supplies a function model for the GL
factors of the tempered inducing data in AGIKMS, *Local intertwining
relations and co-tempered A-packets of classical groups*, §§1.7 and 2.5.
The construction is derived from the smooth-vector and right-derivative
definitions in `Langlands.Representation.Archimedean.StandardModule` and
the function-space requirements on `NormalizedIntertwining.Archimedean.Block`.

For a Hilbert representation \(\tau\) and continuous linear functional
\(\ell\), the coefficient of \(v\) is \(g\mapsto\ell(\tau(g)v)\). Its
right translates are the coefficients of the translates of \(v\). The
kernel of the coefficient map is closed by continuity of each evaluation
and is invariant. If \(\tau\) is irreducible and \(\ell\ne0\), evaluation
at the identity excludes the whole space as kernel, proving injectivity.
For every subgroup, the span of the translated coefficients is the image
of the span of the translated vectors. Injectivity therefore gives an
equivalence of the two finiteness conditions.

For \(GL_n(F)\) with `RCLike F`, the block is the image of the smooth
vectors. Its functions are smooth by composition. The chain rule applied
to the translated orbit and the functional gives `coefficient_derivative`.
Smooth vectors are stable under the group and under the Lie derivative,
so the image satisfies both stability requirements. Unitarity bounds a
coefficient by \(\|\ell\|\,\|v\|\), giving moderate growth with exponent zero.

`coefficientEquiv` restricts the coefficient map to an equivalence of
smooth compact-finite vectors with the block's compact-finite functions.
The compact and Lie actions of the block preserve this image. Pulling
back by injectivity gives the required membership witnesses, and the two
coefficient identities give `coefficientBlock_infinitesimal`.

`block_admissible` applies to any infinitesimally equivalent block when
the Hilbert action is admissible. Pulling a compact intertwiner back by
the inverse equivalence and including into the Hilbert space gives an
injection into the finite-dimensional space of Hilbert intertwiners.
Here `unitaryCompactMatrix` identifies the compact subgroup in GL with
its unitary matrix realization. The comparison does not assert that the
block's compact-finite module is irreducible or assign a Weil parameter.
