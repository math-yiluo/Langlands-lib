# Localization of the pinned source and the inertia normalization

`Langlands.Stabilization.Descent.ParticularChartsStatement` states an auxiliary
implication for the geometric inclusion criterion in `ParticularInclusion`.
It works on a given `GeometricCoefficients.Input F V` over a number field
and writes `X` for its triplet. This file states the implication without
proving it.

## Global choices

* A `GaloisPinningData` on the given component over the algebraic closure
  satisfies `IsRationalSplitting`.
* A rational point `a` changes the twist to `adjointAt X.twist a`, that is,
  the twist followed by conjugation by `a`. On extension of scalars this
  automorphism is the group map of a self-isomorphism of that splitting.
* A `MatrixChart` for the **original** twist and the given Weil projection
  presents exactly `X.L`. Its Weil section takes the value one on the kernel
  of the star action pulled back along the projection. This condition is on
  the choice of the section in the matrix realization.

## Consequences

`Normalized X V` requires the identity matrix paired with the localization
of each local Weil inertia element to belong to the ambient extension at
all finite places outside `V`. The input already contains `levels` there,
including a reductive integral model. The mathematical basis for this
implication is triviality of inertia on the based root datum of such a
model, together with compatibility of the star action with scalar extension
and the commutative square for the local and global projections. The section
condition then gives the specified matrix coordinate. The assertion keeps
exactly `V` and both sets of tests.

For **every** global datum `D` the second conclusion, `Charts X D`, provides
`Source.Ready` globally and at every completion, including the archimedean
places. The rational splitting and change of origin are the global inputs
for the identity corrections and rational origins in those charts. The
charts must present the specified datum and its actual localizations,
including the cocycles. They need not be supplied in advance. The statement
does not assert unramifiedness of arbitrary `D`. Passing from ambient
inertia to inertia in the datum uses the further fixed-extension hypothesis
in `ParticularInclusionStatement`.

## Origin

This is a derived compatibility statement for the Library's `MatrixChart`,
`GeometricCoefficients.Level` and `Endoscopy.Global.Setting` conventions.
It isolates the source data used with the fixed-group construction and the
global relevance and good-place criteria of Mœglin–Waldspurger,
*Stabilisation de la formule des traces tordue* (2016).

* Volume 1, III.6.2, pp. 382–383.
  `moeglin-waldspurger-2016-twisted-stabilization-1`, SHA-256
  `2caeb9f86b89c55698bddaae60350c5dc69407bf9b694284302d0dbc90206f9d`.
* Volume 2, VI.3.1, pp. 644–645, and VII.9.6–7, pp. 930–931.
  `moeglin-waldspurger-2016-twisted-stabilization-2`, SHA-256
  `d74be9abd1d0adad3a89ac125e960dcfb0015fcbaececfe450ce2269c4dbef83`.
