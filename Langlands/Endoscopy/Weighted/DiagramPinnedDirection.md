# The fixed regular cocharacter of a reference pinning

The diagram in Waldspurger, *L’endoscopie tordue n’est pas si tordue*,
15 May 2006 manuscript, §3.2, p. 26, condition (2), requires the
centralizer of the neutral fixed torus to be the original maximal
torus. The unramified construction in §5.9(ii), pp. 69–70, is used
in *A propos du lemme fondamental pondéré tordu*, §5.4, pp. 151–152.
The [fixed torus construction](DiagramFixedSubtorus.md) uses a
geometric regular cocharacter fixed by the twist for this purpose.

`DiagramReference.HasPinning.fixedRegularDirection` deduces this
cocharacter from the [reference pinning](DiagramWeylMove.md) over
the separable closure of the characteristic-zero local field.
For a split pinning \(p\) and an isomorphism \(c:T\to T_p\) of the
reference torus with the pinned torus, `pinnedDirection` is
\(c^{-1}\circ 2\rho^\vee\), where \(2\rho^\vee\) is the sum of the
positive coroots of \(p\).

After inclusion in the group, cancellation of the torus isomorphism
identifies this cocharacter with `p.positiveCorootGm`. The pinning
automorphism fixes that composite by `Iso.positiveCorootGm_comp` in
[`PinnedFixedBruhat`](../Cover/PinnedFixedBruhat.md). Compatibility
of the action with the closed torus inclusion and cancellation of that
inclusion give invariance on \(T\).

The same module proves that the cocharacter is generic, since the
pairing with each root is twice its nonzero height. The centralizer
of a cocharacter agrees with its dynamic centralizer.
`genericCentralizer` identifies this with the centralizer of the pinned
torus, and `maximalTorusCentralizer` identifies the latter with the
image of that torus. Transport along \(c\) preserves the image.
Thus `pinnedDirection_centralizer` gives the required equality on all
test schemes. The construction needs no extra bound on the residue
characteristic.
