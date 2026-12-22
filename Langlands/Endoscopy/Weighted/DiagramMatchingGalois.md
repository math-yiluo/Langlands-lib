# Galois comparison for matching tori

`DiagramMatchingTori` realizes the lattice composite $\pi f$ of a descent
diagram by a morphism of tori over the ground field. The condition on this
morphism is expressed by pairing each character of the quotient with each
cocharacter of the cover in the given splitting charts.

The construction separates three parts of the Galois conditions in
`DiagramLieGalois`.

* `cover` applies Galois covariance of the pairing to the morphism.
  Perfectness then gives equality after projection to the quotient. Both
  sides come from the fixed lattice, where this projection is injective on
  cocharacters, so the equality lifts there even for an isogeny.
* `quotient` uses the dual action in the root chart. Pairing the transport
  identity with the inverse translate of a fixed cocharacter identifies
  the action on quotient characters by `DiagramAmbient.character_ext`.
* `Actions` records the diagram transports, an ambient action realizing
  their lifts, compatibility on the fixed lattice, and invariance of the
  parameter on each simple coroot orbit sum for the based twist. Applying
  `DiagramParameter.norm_iff` separately to every Galois element produces
  a central character and a coboundary correction.

`galois` assembles these results. This is a sufficient criterion derived
from the diagram identities. It assumes the rational morphism and the
stated action and orbit sum data.
