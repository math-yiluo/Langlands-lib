# Split quotients of the minimal smooth compact picture

The map `inducedFamilyCompactEquivariantRightInverse` gives a continuous
complex-linear section of a continuous surjection \(A:X\to Y\) that
intertwines the compact actions. The source is the compact picture for
minimal parabolic induction with isometric Hilbert inducing data. The
target is a compact picture with isometric Banach inducing data.

The kernel of \(A\) is closed and compact-invariant.
`inducedFamilyCompactHaarRetraction` gives a continuous linear retraction
\(r:X\to\ker A\). The map \(B(x)=(Ax,r(x))\) is injective because \(r\)
restricts to the identity on the kernel. For any \(Ax=y\), the vector
\(x-r(x)\) satisfies \(B(x-r(x))=(y,0)\). The Fréchet closed graph lift
applied to \(B\) and \(y\mapsto(y,0)\) supplies the desired section.
The two components of \(B\) commute with the compact actions. Hence the
unique preimage of \((ky,0)\) is the translate by \(k\) of the preimage
of \((y,0)\). The map `inducedFamilyCompactRightInverse` retains the section
and its right inverse identity.
