# Comparing the adelic classes

`Langlands.Endoscopy.TransferFactor.Global.adelicOrbit` proves
`AdelicOrbitStatement`. This is the single-torus comparison underlying
Langlands–Shelstad, *On the definition of transfer factors*, §6.3,
(6.3.1)–(6.3.2) and Lemma 6.3.B. The geometric inputs are
`IsAdelicTwist` and `OrbitGeometry`. The proof uses the coefficient
quotient from `Stabilization.Elliptic.AdelicTorusDuality` and the
variation predicate from `Stabilization.Elliptic.TorusVariation`.

Write $h$ for a geometric adelic conjugator taking the twisted point to
the rational image $t$. Denote its cochain by
$$c_h(\sigma)=h u_\sigma\sigma(h)^{-1}.$$
Galois conjugation fixes the rational target and is compatible with the
cover and torus maps. Comparing $h$ with its conjugate by $\sigma$ shows
that the image of $c_h(\sigma)$ centralizes $t$. The preimage condition
therefore puts $c_h$ in the simply connected preimage torus. Its lift is
locally constant by injectivity of the inclusion and local constancy of
the original function.

For $d(\sigma,\tau)=u_\sigma\sigma(u_\tau)u_{\sigma\tau}^{-1}$,
centrality gives
$$c_h(\sigma)\sigma(c_h(\tau))=d(\sigma,\tau)c_h(\sigma\tau).$$
The defect is diagonal, and the inclusion reflects diagonal points.
Passing to the quotient thus gives a cocycle. At a rational image the
specialization hypothesis supplies a diagonal conjugator, whose cochain
is diagonal at every argument, giving the trivial class.

For conjugation by $x$ over the adeles, multiply the image of $h$ by
$\psi(x)^{-1}$ on the right and use the lifting property. If $k$ is any
conjugator for the new point, then $q=k\psi(x)h^{-1}$, with the images of
$k,h$ understood, centralizes $t$ and belongs to the full torus. The
ratio $c_k c_h^{-1}$ is a genuine cocycle before taking the quotient,
since the two central defects cancel. Under the map $i:T_{sc}\to T$,
the twist identity gives
$$i(c_k(\sigma))=q\,i(c_h(\sigma))\,\sigma(q)^{-1}.$$
Commutativity in $T$ makes the image of the ratio a coboundary. Its
projection represents the product of the second class with the inverse
of the first, giving exactly `IsTorusVariation`.

Finally transport the conjugator by a diagonal element $k$ relating the
two tori. The transported cochain is $k c_h(\sigma) k^{-1}$, whereas the
cochain of $kh$ is $k c_h(\sigma)\sigma(k)^{-1}$. Their discrepancy is
diagonal. Reflection of diagonal points in the second torus identifies
the projected cochain with the cocycle defining `mapAdeleH1`.
