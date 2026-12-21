# The transporter after restriction to the elliptic Levi with the forward Weyl action

The torus comparison in `DiagramForwardRestrictedShift` acts on
cocharacters by the inverse transpose of the character action. This
convention sends each coroot to the coroot indexed by the forward
Weyl permutation.

In Waldspurger, *À propos du lemme fondamental pondéré tordu*, §5.4,
pp. 153–154, (3)–(4), representatives from the smaller Levi are used
for the stable class indexed by \(y\). The comparison of tori must
incorporate the Weyl change from §5.2, pp. 149–150.

`DiagramForwardRestrictedTransportStatement` gives this compatibility. Work
over a characteristic zero field \(F\) with algebraic closure \(K\).
Let \(f:n\to M\) map the larger group downstairs into the ambient
group, and assume its image on \(K\)-points is \(yNy^{-1}\). Suppose
the given geometric torus map \(i\) into \(M_K\) is related to the
torus of \(n\) by [`IsDiagramTorusTransport`](DiagramToralTransport.md)
for the cocharacter map `D.inner`, subgroup \(N\) and element \(y\).

For a [restricted shift](DiagramForwardShiftRestriction.md) `T` with smaller
Levi \(s\), the same relation holds for the composite \(s\to n\to M\)
and `T.small.inner`, with unchanged \(i,N,y\). The lattice comparison
after inclusion is `T.w` acting on `D.inner`. A representative of this
Weyl element can change the auxiliary element of \(N\) allowed in the
transport relation. The conclusion is the smaller torus comparison
used in [`DiagramLeviClassesStatement`](DiagramLeviClasses.md).
