# The maximal datum and the geometric inclusion test

`Langlands.Stabilization.Descent.ParticularInclusionStatement` states a derived
forward implication used at the particular auxiliary occurrence in MW VII.9.7.
It concerns a specified `GeometricCoefficients.System` (written `S : System F V`
in Lean), index `i` and global datum `D` on `X = (S.input i).X`. It concludes
both `(S.input i).Included D` and existence of a **unique index** `j` for which
`((S.family i).datum j).Equivalent D`. It does not assert equality of the two
data, uniqueness of an equivalence, or any count of lifts. This file states
the implication and its geometric auxiliary assertion without proving them.

## Geometric convention

MW VI.3.1 separates the existence of a global rational point of the endoscopic
space from local relevance at every place. The predicate
`ParticularInclusion.geometric X D` implements these two tests in the following
coordinates.

* A `Source` is a pinning and a `MatrixChart` on the given space for its
  given Weil projection. Equality in a dependent sum identifies the chart's
  twisted L-group, cocycle and endoscopic datum with the prescribed triple.
* A `Target` realizes the dual subgroup as the range of a closed matrix
  representation for a quasi-split group. It supplies lifts in this very
  extension implementing the pinned action and a `MatrixNorm` in the same
  chart. `T.N` is the geometric norm chart it determines.
* `T.Realizes P` requires a restriction of the norm to the centres, and an
  `EndoscopicSpace` induced by this restriction, satisfying `P`. Globally
  `P` requires a Galois-fixed point. At each completion we use the actual
  localization of the datum and `SpaceNorm.Relevant`, nonemptiness of the
  set of strongly regular corresponding pairs of I.1.7–10. Local witnesses
  can vary with the place. The definition makes no choice of a single global
  strongly regular pair or compatible local representatives of a global pair.

The general coefficient input has a free predicate `relevant`.
`withGeometric` specifies that field using the above rule and preserves all
other input fields. The statement requires equality of the predicate with
this rule at `i` only. It does not infer this equality from the abstract
system or replace the system by another one.

## Hypotheses and use

`Charts X D` requires global and local *source* charts. In each,
`Source.Pinned` asks for Galois corrections equal to one and a rational point
representing an origin for the pinned twist. `Source.Ready` also requires
the Weil section to be trivial on the kernel of the star action.
`FixedExtension` identifies the matrix element with the dual twist and the
whole extension with the commuting part of the ambient L-group, as in the
fixed-group construction of III.6.2.

`ParticularTargetStatement` is a separate mathematical input. In characteristic
zero, with dense Weil projection and the above pinned, normalized chart and
full fixed extension, it asks for a target with `Target.Strict`. For every
Galois element and torus coordinate, the conjugates of the source point and
its norm are again the source point and norm of a **common** coordinate.
This is the condition for descent of the torus graph at the identity
conjugators. A norm given only up to Weyl conjugacy does not supply this
condition directly. The assertion specifies neither a rational match nor a
fixed point of the contracted product.

The remaining explicit theorem hypotheses are `MatrixRootsStatement`,
`NormGaloisStatement` and `DiagramApproximationStatement`. The geometric
reason for these conditions is that the marked origin and the target point
with torus coordinate one should yield a rational diagram. Its source may
be singular. The closure assertion of I.1.10(ii) is what allows one to obtain
a regular pair at each completion.

For the other clauses of `Included`, `Rigid` requires the centralizer of the
datum's dual inside the ambient dual to be trivial. This controls the subgroup
whose identity component occurs in `EndoscopicDatum.IsElliptic`.
`Normalized X V` requires the identity matrix above localized Weil inertia
in the **ambient** extension at each omitted finite place. It commutes with
the twist, giving the required element of the fixed extension. `X.Particular`
is the outer folding condition used to exclude the quasi-split inner case.
The representative assertion uses the exhaustiveness and distinctness of the
same family, modulo global equivalence. The places `V` and all test data are
unchanged.

## Sources

Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue* (2016).
The predicates and conditional decomposition here specialize the geometric
criteria to the Library's matrix and family coordinates.

* Volume 1, I.1.7–10, pp. 11–14, and III.6.2, pp. 382–383.
  `moeglin-waldspurger-2016-twisted-stabilization-1`, SHA-256
  `2caeb9f86b89c55698bddaae60350c5dc69407bf9b694284302d0dbc90206f9d`.
* Volume 2, VI.3.1, pp. 644–645, and VII.9.6–7, pp. 930–931.
  `moeglin-waldspurger-2016-twisted-stabilization-2`, SHA-256
  `d74be9abd1d0adad3a89ac125e960dcfb0015fcbaececfe450ce2269c4dbef83`.
