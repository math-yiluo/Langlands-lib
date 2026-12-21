# Properties of the fixed-place transfer relations

These are consequences of the algebraic formulation of Mœglin–Waldspurger,
vol. II, X.5.3, p. 1208, in `AdelicLabelTransfer`. They explain how to
use the two relations in a sum over fibers of the labels.

* An infinitesimal character of the auxiliary group has exactly one image
  if and only if it factors through the specialized center.
* An outside character has at most one image for the prescribed levels and
  transfer data. Evaluating the image on a local characteristic function
  $1_{K_v g K_v}$ gives the source character evaluated on its spherical
  pullback, written as the finite linear combination `T.pull v h g`.
* Matching of Frobenius families persists after restriction to the complement
  of a larger finite set. When both families represent elements of the
  enlarged class sets `CA`, the image of the auxiliary class under
  `HeckeTransfer.transfer` is the ambient class.

The spherical statement uses the inputs in `AdelicLevels.Realizes` and
`HeckeTransfer`. It does not prove the existence of lifts for a prescribed
family at every place, nor that two matching almost-everywhere classes
match at a prescribed level.
