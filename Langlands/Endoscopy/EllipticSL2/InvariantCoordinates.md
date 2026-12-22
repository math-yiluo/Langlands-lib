# Matrix coordinates of the relative invariant for elliptic SL₂

For the multiplication torus of $E=F(\omega)$ with $\omega^2=d$, this
module compares `IsTorusTransporterClass` with `IsTransporterClass`.
The application to the invariant of Langlands and Shelstad, *On the definition
of transfer factors*, §3.4, uses the projection formula from `TorusTransporter`.

`torusPoint` and `matrixPoint` invert the affine point equivalences of the
norm-one torus and the special linear group over $F$. For a geometric point
$x$ and $M\in\mathrm{SL}_2(K)$, `geometric_matrix_iff` says that $x$ maps
to $M$ exactly when

$$ M_{11}=M_{00},\qquad M_{10}=dM_{01},\qquad
   x=1\otimes M_{00}+\omega\otimes M_{01} $$

where the last equality denotes the image in the tensor algebra. The forward
direction reads the multiplication matrix and uses `affineTensor_expand`.
The converse applies `tensorCoordinates` to recover the first row and then
the first two equations to recover the second row.

Naturality of the affine point equivalences identifies coefficient extension
and Galois action with applying the corresponding maps entrywise. Thus the
conjugation equation becomes the matrix equation and the above criterion
applies to the left cocycle $g^{-1}\sigma(g)$. This proves both directions
of `isTorusTransporterClass_iff` for the same torus class.

In characteristic zero with $d$ nonsquare, `transporter_of_isInvariantClass`
then sends a relative class for `ellipticChoice` to a matrix transporter of
the base point `embed d z` to $\delta$, with the class pushed forward by
`scToTorus`. This implication needs no choice of a lift of a matrix
transporter back to the simply connected cover.
