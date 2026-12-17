# Matching Haar measures after a change of geometric pointing

`Langlands.Ngo.Nonstandard.haarPointing` proves
[`HaarPointingStatement`](HaarPointing.md). The geometric motivation is the
pointed description of the regular centralizer in Ngô, *Le lemme fondamental
pour les algèbres de Lie*, §1.4.4 and (1.4.5), pp. 13–14, and the transport of
Haar measures just before Theorem 1.12.7, p. 25. The proof assumes the two
covariance laws for character coordinates and shows that the same pairs of
measures match for either choice of pointing.

## Relating the two choices

Pull back the quotient point $c$ to $\operatorname{Spec} F^{\mathrm{sep}}$.
The inverse image of the regular open remains the whole test scheme.
By good characteristic for $A$, [`pointedOrbit`](../PointedOrbitProof.md)
gives a unique Weyl element carrying the lift of $t$ to that of $t'$ in the
frame of $t$. The spectrum of the field has one point, so the two frames
also differ by a unique constant element of $D$. The right translation in
[`existsUnique_translate`](../PointedTranslation.md) combines the inverse
of that Weyl element with the frame change to give $q\in W_A\rtimes D$
with $t\cdot q=t'$.

Choose the isomorphism $e:W_A\to W_B$ from
[`weylComparison`](WeylComparisonProof.md). Compatibility of the outer
actions lets [`weylMonodromy`](WeylMonodromyProof.md) prove equivariance
of $e$ and extend it to $E(w,d)=(e(w),d)$ on the semidirect products.
By [`weylTwistIso`](WeylTwistIsoProof.md), $e$ descends to an isomorphism
of the twisted Weyl groups. Since the second lattice index is a unit in $k$,
[`pairedWeylAction`](PairedWeylActionProof.md) gives equivariance of the
paired Cartan comparison $g$ under this isomorphism. Thus
`mapPointing_translate` gives
$$
  g_*(t)\cdot E(q)=g_*(t\cdot q)=g_*(t').
$$
This supplies the translation for the prescribed pointings on the second
side directly, so the orbit argument only uses regularity on the first side.

## The inverse label on characters

Write $L_a$ and $L_b$ for the character actions of the two `weylLift` maps.
The covariance hypotheses applied to the two translations give
$l'=l\circ L_a(q)$ and $m'=m\circ L_b(E(q))$. The lemma `coordinateChange`
cancels the original identification in $(l\circ x)^{-1}\circ l=x^{-1}$.
Applying it on both sides and using preservation of inverses gives
$$
  (l')^{-1}l=L_a(q^{-1}),\qquad (m')^{-1}m=L_b(E(q^{-1})).
$$
The square supplied by `weylMonodromy` at $q^{-1}$ therefore reads
$$
  ((l')^{-1}l)_{\mathbb Q}\circ\psi^*
    =\psi^*\circ((m')^{-1}m)_{\mathbb Q},
  \qquad \psi^*:X_{B,\mathbb Q}\longrightarrow X_{A,\mathbb Q}.
$$
This proves `CompatibleSquare`. Finally,
[`pairedHaarCoordinates`](PairedHaarCoordinatesProof.md) applies to this
square. For any measures $\mu,\nu$, the same multiplier and morphism
witness `PairedHaar` in either set of coordinates. Existence of a matching
partner is a separate question.
