# Fixed cocharacters of the generic lift

For an action $\rho$ on a based datum with character lattice $X$ and a set
$S$ of root indices, `integralFixedFlat` consists of the integral linear
forms on $X$ which vanish on the roots in $S$ and are invariant under
$\rho$. For a toral Galois action, `fixedCocharacters` consists of forms
invariant under the corrected action on $X$.

## The elliptic element

Suppose the prescribed action factors as $\rho\circ p$ for a surjection
$p$ from the Galois group. Assume some element acts by a map satisfying
`IsLeviElliptic S`. Then `ToralGaloisAction.fixedCocharacters_eq` identifies
the two submodules above. Indeed every invariant form vanishes on $S$ by
that single element. On any form vanishing there, the Weyl corrections
disappear by `leviWeyl_fixes` from `AuxiliaryWeyl`. Surjectivity of $p$
then identifies invariance for the two actions.

For a `GenericLift` in a compatible tower $F\subset E\subset L$ over the
quotient and cover function fields of the chart at `true`, assume $L/F$
is normal. The projection of `DiagonalToralLift` is surjective and the lift
supplies an elliptic element over $E$. Hence `fixed_endoscopic` identifies
the fixed cocharacters with `integralFixedFlat` for the endoscopic Levi.

## Comparison with the original Levi

`mem_integralFixedFlat_iff` uses the perfect root datum pairing to write an
integral form as pairing with a cocharacter $y$. The form belongs to the
integral flat precisely when the corresponding vector belongs to `fixedFlat`
in the chosen real frame. Evaluation on integral characters is given by
`InvariantFrame.eval_vector`. Invariance extends to rational characters by
tensor induction, and the converse follows by injectivity of the integer
cast into the reals.

For a `RootInduction` and a finite-dimensional real inner product space
with an invariant frame for the original action, `InvariantFrame.twist`
gives invariance for the endoscopic action. By `center_index_iff` from
`CenterFlatIndex`, the centre inclusion and the ellipticity condition of
the induction identify the two real fixed flats. Testing this equality
on every integral cocharacter proves `RootInduction.integralFixedFlat_eq`.
Composing with the first comparison gives `fixed_original` in the same
integral dual lattice.
