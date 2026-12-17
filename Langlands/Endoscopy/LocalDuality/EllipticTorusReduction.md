# Elliptic maximal tori from realized elliptic Weyl twists

`LocalEllipticTorusReductionStatement` asserts that
[`LocalEllipticTorusStatement`](EllipticTorus.md) follows from three
statements:

- [`ScTorusRootDatumStatement`](ScTorusRootDatum.md): for a connected
  reductive group over a field and a `Choice` of maximal torus and simply
  connected derived cover, the inverse image $U$ of the torus in the cover has,
  after base change to the separable closure $K$, a reduced root datum whose
  roots separate cocharacters, with a continuous Galois action extending the
  Galois action on $X_*(U_K)$;
- [`WeylTwistRealizationStatement`](WeylTwistRealization.md): for a
  quasi-split group over a nonarchimedean local field there is a choice for
  which every elliptic Weyl twist of that Galois action (one without nonzero
  fixed coweights) is the Galois action on the cocharacters of the inverse
  image torus of another choice;
- [`EllipticWeylTwistStatement`](EllipticWeylTwist.md): over a
  nonarchimedean local field, every continuous Galois action on such a root
  datum has a Weyl twist without nonzero fixed coweights.

This is the route indicated in the paired page of `LocalEllipticTorusStatement`:
twist a torus lying in a rational Borel subgroup by a Weyl cocycle whose
twisted action fixes no cocharacter of the semisimple part, and realize the
twist by an actual maximal torus. The implication itself is formal: an
isomorphism of cocharacter lattices intertwining the twisted action with the
Galois action of the new torus carries fixed vectors to fixed vectors.

This file states the implication and does not prove it.
