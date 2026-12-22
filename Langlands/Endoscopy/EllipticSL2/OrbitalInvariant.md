# The relative invariant and the sign of a rational orbit

This module evaluates the ordinary quasi-split factor of Langlands and
Shelstad, *On the definition of transfer factors*, §3.4, for the quadratic
elliptic datum of SL₂ and the multiplication embedding. For a matching pair
$z=a+b\omega$, $\delta\in\mathrm{SL}_2(F)$, where $\omega^2=d$ and
$E=F(\omega)$ is quadratic, `orbitalClass` is the boundary of
$u=\delta_{01}/b$. Here the indices start at zero, $b\ne0$ and the trace
of $\delta$ is $2a$.

## The image in the norm-one torus

Assume characteristic zero and `LocalClasses d`. The theorem
`isTorusTransporterClass_iff_orbitalClass` uses `conjugacy` to obtain both
a geometric special linear transporter and a rational general linear
transporter $B$. The theorem `transporter` identifies every geometric
transporter class with the boundary of $\det B$. The entry formula of
`LocalClasses` equates the norm signs of $u$ and $\det B$. Injectivity of
the isomorphism from the norm quotient to the group of signs and the
boundary isomorphism now identify the two boundary classes. The coordinate
comparison in `InvariantCoordinates` gives the result for scheme points.

By `isTorusTransporterClass_iff_exists_invariantClass` and simple connectedness
of SL₂, `invariant_image_iff` says that the image of the set of relative
classes under the map from the preimage torus is exactly the singleton
consisting of `orbitalClass`.

## The value of the factor

Over a characteristic zero nonarchimedean local field, `localStatement`
supplies `LocalClasses d`. Use a separable closure, an embedding of $E$ and
the dense Galois map of the quadratic datum. Theorem
`isDeltaIIIOneValue_iff_classSign` states that a complex unit is a value of
$\Delta_{III_1}$ precisely when its complex value equals
$\mathrm{classSign}(z,\delta)=\kappa_{E/F}(u)$.

The proof evaluates the norm-one pairing on `orbitalClass` by taking the
second boundary in `quadraticKappa_boundary_pairing_div` to be the boundary
of one. The reduction `quadratic_isDeltaIIIOneValue_iff` accounts for the
inverse in the factor using the order of the quadratic dual point. The
image calculation then gives both directions. Torus duality provides a
pairing value, and equality after coercion determines a complex unit uniquely,
proving `existsUnique_deltaIIIOne`.
