# Cocycle vanishing for simply connected split Cartan faces of type E₈

`NumberFieldSplitTypeE8CartanFaceVanishingReductionStatement` concerns a simply connected
group scheme `G` over a totally complex number field `K` with a supplied split pinning
`p`. An injection `f` of the simple vertices of `p` into `Fin 8` identifies every ordered
Cartan entry of the pinning with the corresponding entry of `CartanMatrix.E 8`, and `f` is
not surjective: the Dynkin diagram of `G` is the diagram of `E₈` with at least one vertex
removed. The statement has two premises:

* `NumberFieldTotallyComplexQuasiSplitInnerTypeE6VanishingStatement`: over totally complex
  number fields, cocycles of simply connected quasi-split groups of type `E₆` with trivial
  star action on the vertices are trivial on finite Galois field covers;
* `NumberFieldTotallyComplexTypeE7Statement`: the same for simply connected quasi-split
  groups of type `E₇`.

Its conclusion is that every cocycle of `G` on a finite Galois field cover
`Spec L → Spec K` is trivial. The module proves the statement
(`numberFieldSplitTypeE8CartanFaceVanishingReduction`); it does not prove the two
premises.

## Proof

The proof is the one of `numberFieldSplitTypeE7CartanFaceVanishingReduction` in the module
`NumberFieldSplitTypeE7CartanFaceVanishingReduction`, with `E₈` in place of `E₇` and one
more type among the factors.

A simply connected group is a finite product of almost-simple simply connected factors
(`IsSimplyConnected.almostSimpleProduct`), and a cocycle of a product is trivial when its
components are (`Cocycle.isTrivial_of_pi`). Each factor has a split maximal torus, the
factor of the torus of `p`; it is therefore absolutely almost simple
(`AlmostSimpleFieldAscent.of_split_maximalTorus`). The induced base of the root datum of
the factor maps injectively to the simple vertices of `p` and preserves the Cartan entries
(`pairing_simpleRootIndexEquiv`). `TitsIndexData.exists_cartanEquiv_of_splitPinning`
transports this to the vertices of a Tits index of the factor. Composing with `f` gives an
injection of these vertices into `Fin 8` that preserves the Cartan entries and is not
surjective.

For such a factor, `absolutelyAlmostSimpleCartanClassification` lists the possible Cartan
matrices. The entries inherited from `CartanMatrix.E 8` are simply laced, which excludes
the types `B`, `C`, `F₄` and `G₂`. The rank is less than eight, which excludes `E₈`. Every
vertex of a split group is distinguished and fixed by the star action, and the group is
quasi-split. The cocycle is locally trivial because the group is simply connected and `K`
is totally complex (`Cocycle.locallyTrivial_of_totallyComplex`). In type `A` the cocycle
is trivial by the Hasse principle for inner forms of type `A`
(`numberFieldInnerTypeASimplyConnectedGaloisHasseKernel_of_reducedNormLocality` with
`numberFieldReducedNormLocality`). In type `D` it is trivial by
`numberFieldTypeDVectorVertexHasse`, applied to the vertex numbered zero. In types `E₆`
and `E₇` it is trivial by the two premises.

## Mathematical origin

The centralizer of a closed split line (a closed subgroup isomorphic to the
multiplicative group) in a split simply connected semisimple group has a split simply
connected derived group whose Dynkin diagram is a proper subdiagram of the ambient
diagram; this is the scope of `splitLineCentralizerCartanFace`. Properness needs the
positive rank of the line: the centralizer of the trivial torus is the whole group. The
proof of Proposition 6.22 in V. Platonov and A. Rapinchuk, *Algebraic Groups and Number
Theory* (1994), §6.8, printed p. 378 (PDF p. 388), takes, in the inner-form case, a
maximal split torus of the isotropic twist, which has positive rank, and its last step
uses the vanishing of the first cohomology of the derived group of the centralizer of
that torus. For type `E₈` the proper subdiagrams have components of
types `A`, `D`, `E₆` and `E₇`, for which the book has the vanishing over totally complex
number fields from Theorems 6.4 and 6.6 in the cases proved before `E₈` (printed p. 393,
PDF p. 403). The statement on a supplied proper Cartan embedding, with the `E₆` and `E₇`
results as premises, is a derived formulation of this step and is not stated in the book.
