# The pinned comparison at the exceptional auxiliary index

In *Stabilisation de la formule des traces tordue*, III.6.2, pp. 381–382,
Mœglin and Waldspurger choose the maximal datum of a particular triplet
using the pinned dual twist and the fixed dual group with its Weil action.
In VII.9.7, p. 931, the equality case of the exceptional calculation uses
this representative. The sources are the two volumes
`moeglin-waldspurger-2016-twisted-stabilization-1` (SHA-256
`2caeb9f86b89c55698bddaae60350c5dc69407bf9b694284302d0dbc90206f9d`)
and `moeglin-waldspurger-2016-twisted-stabilization-2` (SHA-256
`d74be9abd1d0adad3a89ac125e960dcfb0015fcbaececfe450ce2269c4dbef83`).

`ParticularDual.OccurrenceStatement` specializes the forward construction
to any `Nonstandard.Auxiliary U W` over a number field and finite set of
places. For the given auxiliary object $L$ the exceptional membership at
its index implies that the triplet $X$ there is particular. The first
conclusion asks for a host and a compatible pinning. These retain the
trivial prescribed cocycle, the marked rational point, the splitting over
the field of definition and its projections after restriction of scalars.

For **each** such host and compatible pinning $p$, the statement asks for
finite blocks giving both normalization inclusions, the unit cocycle on
Weil pullbacks, and the global and local quasi-split dual models. It then
requires the following conclusions when `Uses X p.d` holds. This condition
means that the Galois matrix L-group and twist already selected in $X$
together equal the coordinates of some blocks for this pinning and twist.
Choosing this pair when forming the occurrence is an external input.
Normalization alone does not specify the action on the based root datum.

* `Aligned` compares the original twist with the pinned one after changing
  the origin at the marked point. On the original root indices the based
  twist acts by the given diagram automorphism in each factor. The star
  action postcomposes the embedding and leaves the factor index unchanged.
  Dualization in `Aligned` takes the inverse root permutation.
* A single `Comparison` uses the given Weil pullback and matrix twist.
  It identifies the full fixed dual and requires its connectedness. Its
  maximal datum has left coefficient one and contains the Weil section.
* For every framed presentation of the very same parameter source and
  every geometric root datum on that frame there is a stable base. For
  every base stable under the twist and the Galois action on orbits there
  is an alignment with the pinning and a `Torus` comparison for this same
  maximal datum. This includes the projected coroot and its orbit norm
  in the simply connected resolution.

The system, selected parameter and both test maps remain those of $L$.
The statement neither constructs an auxiliary occurrence or a presentation
of its parameter source nor asserts membership in an endoscopic family.
