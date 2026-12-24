# Comparing Levi preimages in derived covers

`LeviPreimage q i j f` expresses the square used to pass to the inverse
image of a Levi in the simply connected cover of the derived group in
Waldspurger, *À propos du lemme fondamental pondéré tordu*, §§1.3 and 4.4,
and the further restriction in §5.4, pp. 153–155. The square has horizontal
inclusions $j:P\to H$ and $i:R\to G$, with vertical maps $f:P\to R$ and
$q:H\to G$. It commutes and $j$ represents the full inverse image of the
range of $i$. These requirements make sense for arbitrary group schemes
over a common base and do not require that the subgroups be Levi subgroups.

* `baseChange` transports the square using compatibility of subgroup
  ranges and inverse images with base change.
* `restrict` composes two such squares horizontally. On every test scheme,
  a point above the smaller subgroup factors first through $j$. Canceling
  $i$ identifies its projection with the smaller subgroup point, so the
  second inverse image property gives the remaining factorization.
* `compare` identifies two representations of the same inverse image.
  Canceling the lower inclusion proves that this isomorphism respects the
  maps to the Levi. `compareOver` allows different ambient groups with an
  isomorphism of ambient arrows identifying the lower inclusions. That
  isomorphism itself gives a square to which `restrict` applies.
* `lift` works over a field with two simply connected derived covers. An
  ambient isomorphism induces maps of derived subgroups in both directions.
  Their composites are identities by cancellation of the inclusions.
  The universal property of the covers then lifts the derived isomorphism.
