# Block scalars in the even orthogonal frame

For a cut interval, `TorusGeneration.evenAxis` sums its coordinate
cocharacters. After the last-axis sign prescribed by `Even.turn`, this sum
lies in the split center of the flag Levi. Indeed `evenBlockGeometry` gives
the signed sum up to an overall sign as the block cocharacter of the first
index. Membership in the split center is closed under negation.

`even_interval` applies the symplectic calculation `read_splitBC` to the
common diagonal embedding of the GL blocks and their duals. For any unit
$\pi$ of the base field, the element with scalar $\pi$ in a single GL block
and identity elsewhere reads as the corresponding diagonal cocharacter
at the image of $\pi$ in the splitting field. The two chart formulas make
the orientation explicit.

* In `read_even_block` the last coordinate is outside every interval.
  The cocharacter is zero there, so its diagonal commutes with the change of
  basis on the binary plane.
* In `read_even_wing` the wing root in the splitting field equals the
  chosen root or its negative. In the first case the two basis changes
  coincide. In the second they differ by the swap of the middle coordinates,
  which reverses the last cocharacter coordinate by `Geometry.swap_diag`.

These are auxiliary matrix calculations for the unramified twists of
AGIKMS, arXiv:2410.13504v3, §§1.7–1.8 and 2.1–2.3, using the rational
even orthogonal coordinates of §§1.2 and A.3. Retaining the sign is
necessary for a general scalar, since inversion need not fix it.
