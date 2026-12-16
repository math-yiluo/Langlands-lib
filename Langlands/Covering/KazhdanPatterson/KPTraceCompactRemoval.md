# A local cutoff for a compact adelic set modulo scalars

`kpTraceCompactRemoval` proves `KPTraceCompactRemovalStatement`. Fix a finite
place $v$ with trace data and a compact subset $\Omega$ of the adelic general
linear group. There is a `KPTracePlace.Removal` set $U$ at $v$ with the following
property. Suppose an adelic scalar multiple $g$ of a conjugate of a rational
matrix $x$ belongs to $\Omega$. If $g$ is regular semisimple at some finite
place and $g_v$ lies outside $U$, then $x$ is regular elliptic over the number
field. In particular the scalar is unrestricted, and the finite place testing
regularity may depend on $g$.

## Proof

This is an adelic application of `KPTracePlace.finiteCut`. The use of the
adjoint discriminant permits arbitrary scalar translates. The ring version of
the discriminant in `BaseChange.AuxiliaryTransfer` is continuous on adelic
matrices because its defining matrix has continuous entries and characteristic
polynomial coefficients are continuous. The discriminant of $g$ is the
principal adele of the discriminant of $x$. To prove this, evaluate at every
place and use the discriminant identities for base change, conjugation and
scalar multiplication.

By closedness and discreteness of the principal adeles, only finitely many
rational discriminants are possible in the compact image of $\Omega$. Use
their images at $v$ to choose $U$. Regularity at one place gives a nonzero
discriminant and hence regularity at $v$. Outside $U$ this yields ellipticity
at $v$. Remove the scalar and conjugation, then descend regular ellipticity
along the field embedding into the completion.
