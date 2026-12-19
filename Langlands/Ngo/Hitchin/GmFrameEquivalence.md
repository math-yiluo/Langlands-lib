# The frame functor is fully faithful

This module proves that the frame functor `frameFunctor Y` of
`GmFrameTorsor` is faithful (`faithful`) and full (`full`). Both arguments use
fpqc descent of morphisms of line bundles along the structure map of the frame
torsor, which is flat, surjective and locally of finite presentation.

## Generic lemmas on descent data

For a pseudofunctor $F$ on $C^{\mathrm{op}}$:

- `presheafHom_identity_restrict`: restricting the section of an arrow over the
  identity slice is its pullback.
- `canonicalHom p M q f₁ f₂` is the canonical arrow between the pullbacks of
  $p^*M$ along two maps $f_1, f_2$ with $f_1 p = f_2 p = q$, with
  `canonicalHom_self`, `canonicalHom_comp` and `canonicalHom_pullHom`.
- `twistedDescentData` is the descent datum on $p^*M$ along $p$ whose gluing
  arrows are the canonical ones composed with a family of automorphisms
  `twist`, assumed compatible with restriction, trivial on the diagonal and
  satisfying the twisted cocycle identity. `pullHom_eq_of_comm`: for an arrow
  $e : p^*M \to p^*N$ intertwining the twisted gluing arrows of $p^*M$ with
  the canonical ones of $p^*N$, the restrictions of $e$ along $f_1$ and $f_2$
  differ by the twist. `twisted_pullHom_eq` applies this to the arrow given by
  an isomorphism from the descent datum of an object $N$ to the twisted
  datum.

These lemmas are proved for an arbitrary pseudofunctor and only then applied to
`PicardGroupoid.pseudofunctor`.

## Descent along a covering map

For $p : X \to Y$ flat, surjective and locally of finite presentation,
`ofArrows_mem_fpqc` shows that the single arrow $p$ generates a covering sieve
of the fpqc topology (via `Scheme.Hom.singleton_mem_fppfPrecoverage`).
`isSheafFor_presheafHom` then follows from full faithfulness of the descent
functor of the Picard pseudofunctor
(`fullyFaithfulToDescentData`). Consequently `pullback_map_injective`:
two arrows $L \to M$ with equal pullbacks along $p$ are equal, and
`exists_pullback_map_eq`: an arrow $p^*L \to p^*M$ whose two restrictions to
every pair of points of $X$ over the same point agree is a pullback.

## Further lemmas

- `unitHomEquiv_comm`: scalar automorphisms commute with every arrow of line
  bundles on one scheme (`LineBundle.unitAutEquiv_conjugate`).
- `torsorDiff_comp`, `torsorDiff_self`, `torsorDiff_mul`: the difference
  `torsorDiff` of two points of a torsor is compatible with restriction, trivial
  on equal points, and multiplicative.

## Full faithfulness

Write $X_L$ for the frame torsor of $L$ and $\tau_L$ (`tautFrame L`) for the
frame of the identity point of $X_L$, an isomorphism
$\mathcal O \simeq L$ after pullback to $X_L$.

*Faithful.* By `frameEquiv_map_id`, the value of `frameFunctor Y` on $v$
determines $\tau_L$ followed by the pullback of $v$; cancelling the isomorphism
$\tau_L$ and applying `pullback_map_injective` gives $v$.

*Full.* Given a torsor arrow $\varphi : X_L \to X_M$, `torsorArrow φ` is
$\tau_L^{-1}$ followed by the frame of $\varphi$ applied to the identity point,
an arrow $L \to M$ after pullback to $X_L$. By
`frameEquiv_restrict_torsorArrow`, its restriction along a point $q$ carries
the frame of $q$ to the frame of $\varphi(q)$. Two points $q_1, q_2$ over the
same point differ by a unit $g$; equivariance of $\varphi$ and
`frameEquiv_smul` give `torsorArrow_compatible`, the descent condition. Then
`exists_pullback_map_eq` gives $v : L \to M$ with this pullback, and
`realize_hom_ext` identifies the image of $v$ with $\varphi$.
