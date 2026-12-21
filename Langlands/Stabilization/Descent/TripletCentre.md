# The central intersection in the triplet count

Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*,
vol. 2, VI.6.5, p. 710, reduce the last step of (4) to

$$Z(\widehat M)^{\Gamma_F}\cap\operatorname{Aut}_{\widehat G}(G')
\subset \widehat M' Z(\widehat G)^{\Gamma_F}.$$

`TripletCentreStatement` gives this inclusion for `EndoscopicDatum` in
common torus coordinates. The left side uses `fixedG R` transported by
`ι` and `D.aut`. The two groups on the right are the image of `E.dual`
and `fixedG L`. The conclusion gives both an explicit factorization
$x=ι(m)z$ and containment in the join used in
[the index computation](TripletMultiplicity.md). In particular, intersecting
on the left with a subgroup of `D.aut` gives the corresponding inclusion
for a triplet stabilizer.

## Torus coordinates

`TripletTorus` specifies the compatibility needed for the argument on
p. 710. Let `D` and `E` be the ambient and Levi data over the same group
$W$. A matrix homomorphism `ι` transports Levi matrices to the ambient
coordinates. For a based root datum $X$ the common torus is
`DualTorus X`, the complex characters of the cocharacter lattice. The
following are hypotheses on these coordinates.

* The torus embeds continuously by `e` into the Levi dual group with
  respect to pointwise evaluation. Its image contains the fixed Levi
  centre. The inverse image of the ambient dual centre under `ι ∘ e` is
  `dualCentre X`, the annihilator of the coroots.
* A finite group acts through automorphisms preserving the base of $X$.
  A homomorphism $\gamma$ from $W$ and an element $\theta$ of this group
  describe respectively the action of lifts and the twist. The action on
  complex points is `dualAction`.
* For each $w\in W$ some lift to the Levi L-group acts on the embedded
  torus by $\gamma(w)$. Every lift to the ambient L-group acts this way
  on the image of `dualCentre X`. The two twisted elements act by
  $\theta$ in their respective coordinates.

These data express the use of a pinned finite action in the induced
quotient torus argument of VI.6.5. The statement is conditional on these
coordinates and does not construct a pinning from abstract matrix data.
Only the action on the centre is required of arbitrary ambient lifts.
