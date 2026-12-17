# Orienting a signed real chart

`Langlands.Endoscopy.Real.realEllipticFrame` proves
[`RealEllipticFrameStatement`](RealEllipticFrameStatement.md). Given a real
chart $e$ of signs $s$, a complex chart $E$ extending it and any $r$ with
$r^2=d$, we keep all ordinary complex coordinates and arrange for the frame
to have determinant one. The freedom to do this comes from the two axes of
the zero-frequency plane.

## The two possible determinants

Put $Q=\operatorname{frame}(r,E)$ and let $\tau$ take each axis to its
opposite in the same plane. By `EllipticFrame.isometry`, the pairing of
column $i$ with column $\tau j$ is

$$
\sum_k Q_{ki} Q_{\tau k,\tau j} = [\tau i=\tau j] = [i=j].
$$

Thus $Q^{\mathsf T} Q[\tau,\tau]=I$, where the second matrix reindexes
both rows and columns of $Q$ by $\tau$. Transposition and simultaneous
reindexing each preserve the determinant, so `det_sq` gives
$\det(Q)^2=1$. If $\det(Q)=1$, the original charts suffice.

## Reversing the orientation

For $\det(Q)=-1$, let $S$ be `EllipticPlanes.lastSwap`, which exchanges
only the two final isotropic coordinates. To realize $F=S\circ E$ over the
reals, `swapped_chart` applies
[`realEllipticTwistedInvariant`](RealEllipticTwistedInvariantProof.md) to
the identity circle tuple. Its rotation is the identity, so the resulting
real isometry $J$ agrees on real vectors with `E.mirror`, the transport of
$S$ through $E$. In particular, $E(Jx)=S(E(x))$ on real vectors, with the
real vectors included in the complex space.

The real chart `e.conjugate J⁻¹` has coordinates $e\circ J$ and the same
signs as $e$. The displayed compatibility and `E.real` identify its
extension with $F$. On the last plane the first coordinate becomes
$s_{\mathrm{last}}\bar z$ because $S$ exchanges $(z,s_{\mathrm{last}}\bar z)$.
The identity `cross_lastSwap` verifies the complex pairing. The signed
conjugation on each pair commutes with $S$, as seen separately at `none`
and `some i`. At every `some i`, $F$ and $E$ agree on all complex vectors.

Finally, `det_swapped` applies $S^{-1}$ to each paired standard basis
vector. It sends the vector for axis $i$ to that for $\sigma i$, where
$\sigma$ transposes `inl none` and `inr none`. By `EllipticFrame.column`,
column $i$ of the new frame is column $\sigma i$ of $Q$. Hence
`Matrix.det_permute'` gives determinant $-\det(Q)=1$. The two final axes
are distinct even for $m=0$, when there are no ordinary coordinates to fix.
