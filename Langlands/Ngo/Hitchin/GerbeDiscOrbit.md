# The gerbe and extension across the missing points

In the construction of Ngô, *Le lemme fondamental pour les algèbres de Lie*,
§4.15, p. 84, one glues modifications and then acts by global centralizer
torsors. The following criterion for reaching every object is derived from
this construction. It concerns the groupoids before the diagonal quotient.

Fix the smooth separated curve over a perfect field, a test algebra, the
finite set of closed points with disc coordinates and a reference pair in
the prescribed characteristic fiber. Use the affine, flat, locally finitely
presented groups and affine characteristic morphism of `DiscProduct`.
The commutative group over the characteristic base acts through the given
stabilizer evaluation.

* `PunctureSections` asks for a section of every torsor under the pulled-back
  centralizer on every punctured disc. In `restrictTorsor_essSurj`, take any
  torsor on the complement and the disc pieces of the global unit torsor.
  On a puncture two sections give trivializations, hence a transition arrow.
  Apply the inverse patching equivalence. Its counit on the open part
  identifies the restriction with the original torsor.
* `gerbePairOrbit` requires a gerbe presentation on an open of the field
  scheme and an open of the characteristic scheme whose whole inverse image
  lies there. The parameter must land in this second open on the complement.
  The band gives simple transitivity on frames and the gerbe gives local
  conjugacy. `regularPairOrbit` then constructs the orbit and its comparison
  with global translation. `gerbePairOrbit_essSurj` gives an open torsor for
  every restricted pair up to isomorphism.
* `productMap_essSurj_of_punctures` combines the two essential surjectivities
  by `productMap_essSurj`. One extends the open translating torsor and
  translates back to obtain a pair framed on the complement. The framing
  recovers its disc modifications.

This argument leaves local vanishing as a hypothesis. It makes no assertion
about representability, properness or the topology of the quotient.
