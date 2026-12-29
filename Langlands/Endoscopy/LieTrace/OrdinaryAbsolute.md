# Separating the relative Lie transfer factor

The relative factor of `OrdinaryContext.RelativeValue` uses two
diagrams, a quotient torus \(U\) and a pairing on \(H^1(F,U)\).
For a trivial twisting cochain `RelativeValue.absolute` expresses the
result as a quotient of values attached separately to the two diagrams.
This follows from the defining equations of `RelativeCocycle` and
`IsSUElement` by naturality of the Tate–Nakayama pairing.

For the first diagram write \(h\) for its lift and \(T_{\rm sc}\) for
the preimage of its target torus in the simply connected cover.
Triviality of the twisting cochain gives points \(t_\sigma\) of
\(T_{\rm sc}\) mapping to \(h\,\sigma(h)^{-1}\). The inclusion on
points is injective and equivariant, so these points form a cocycle.
Local constancy follows from that of the Galois orbit map of \(h\).
The same argument gives \(t'\) for the second diagram.

With \(\ell,r\) the two maps to \(U\), the relative class is
\(\ell_*[t]^{-1}r_*[t']\). The dual element on \(U\) pulls back along
each map to the restriction of that diagram's dual element to its cover
torus. Write \(a,b\) for the respective pairings against \([t],[t']\).
The homomorphism property and `hasTorusValue_torusH1Map` show that the
relative pairing is \(a^{-1}b\). Thus the full expression is
\[
    \frac{I}{I'}a^{-1}b=\frac{I/a}{I'/b}.
\]
`Diagram.AbsoluteValue` records the choices exhibiting \(I/a\).
The separation is existential and does not require uniqueness of all
the diagram choices.

`OrdinaryGeometry.eq_of_absolute` applies this identity when the second
pair has prescribed factor one. A common nonzero scalar in both
absolute values cancels. The result requires the proposed evaluations
on all diagrams for the two pairs and does not establish those
evaluations or the existence of a normalized pair.
