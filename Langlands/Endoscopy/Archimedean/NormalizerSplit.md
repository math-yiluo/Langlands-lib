# Twisted normalizers and the zero Levi

This is a derived finiteness result for the elliptic parameters in
Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*,
vol. 1, IV.1.1–2. It concerns the discrete labels used to study finite
compact type support.

Let $P$ be a parabolic pair and $M$ its full Levi. For a normalizer lift,
`HasRestriction P σ` means that the Levi equals $M$ and that its inducing
representation restricted to the zero Levi is unitarily equivalent to
$\sigma$. The split exponent is unrestricted.

`NormalizerSplitStatement` assumes a real reductive group of inner type
and a base point $\delta$ of the twisted space. A real Lie automorphism
$\theta$ must intertwine the exponential with the action at $\delta$ and
preserve the Lie split component of the ambient group. Preservation of
this component is an explicit hypothesis. The action at $\delta$ must
have finite order on the group centre.

For every twisted point normalizing $M$, the action on the exponentials
of the split part of $P$ then comes from a periodic linear map in
`splitActions P θ`. In particular, for unitary $\omega$ and an elliptic
section normalized at zero split character, only finitely many indices
satisfy `HasRestriction P σ`. This conclusion concerns a fixed pair $P$
and a fixed unitary equivalence class on its zero Levi. It does not
require that the definition of ellipticity use the same parabolic pair
as the one specifying the restriction.
