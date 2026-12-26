# The two computations of the support trace

`starInfinitesimal` proves `StarInfinitesimalStatement` (module
`Langlands.Endoscopy.CoTempered.StarInfinitesimal`) with all its hypotheses
and its universe parameters `u g r i o t v k a l s`. Write
`λ(φ)(w) = artinLambda F E φ w` for the restriction of a parameter to the
Weil group along `w ↦ (w, d_w)`, where `d_w` is the norm diagonal
`(artinNorm F E).diagonal w`. The proof evaluates the given trace on the
inducing class in two ways, obtains equal traces of `λ(φ_{ψ₀})` and
`λ(φπ₀)` at every Weil element, and turns this equality into one matrix
conjugating the two restrictions.

## Transport to the marked summand

The domain condition `A.domain R H` gives `X.factors.place T.base = A.P`
and `HEq H.ordinary.segment A.E.segment`. `StarCuspidalTrace.move`
substitutes these, so the given `StarCuspidalTrace D A.P S A.E.segment`
becomes a trace for the place and the segment family of the marked summand.

## The associated side: `StarCuspidalTrace.source`

Let `ω` be the inducing class, the label of the packet of `p.residual` at
`T.inducingOcc`.

* `Z.Assigned D` matches occurrences. Inverting the matching gives an
  occurrence `j` of the original tempered key `Z.swap.original` such that
  `ω` is the `D`-dual of `Z.swap.old.label j`. The two group labels are
  identified by `B.unique` and the equalities `B.group_eq`.
* The field `dual` removes the duality, and the field `tempered` at the
  tempered key `Z.swap.original` gives the value at `e v` as
  `trace φ((v, d), d)`, where `φ` represents `Z.swap.φ`, `e` is
  `T.field₀.move` and `d` is the diagonal at `e v`.
* By `Z.swap.swapped`, `swapRep φ` is conjugate to the representative `ψ`
  of the residual parameter given by `T.inducingParam`. Interchanging the
  two `SL₂` arguments fixes the common diagonal `((v, d), d)`, and
  conjugation preserves traces (`Matrix.trace_units_conj`).
* `T.inducingParam` identifies `trace ψ((v, d), d)` with
  `trace λ(associatedArtinRep X.factors.ψ₀)(e v)`. Since `e` is surjective,
  this holds at every Weil element.

## The ordinary side: `StarCuspidalTrace.ordinary`

* `H.hnt.standard₀` presents the inducing representation as the head of a
  standard module over the tempered tail `H.hnt.τ₀` with multisegment
  `H.hnt.m₀`. `standard` transports this along `H.ordinary.group` and
  `H.ordinary.label` to the label of `H.ordinary.key` at
  `H.ordinary.occ`, and `T.inducing` rewrites the head as `ω`.
* The surjection onto the head and the field `quotient` give
  `value ω w = value(tail) w + P.increment S seg H.hnt.m₀ w`.
* The tail is tempered. The field `tempered` and `H.ordinary.parameter`
  evaluate its value as `character H.ordinary.φ (w, d_w)`.
* `H.ordinary.decomposes` realizes `X.factors.φπ₀` by `H.ordinary.φ`
  followed by the paired segments. By `Realizes.character_eq`,
  `character X.factors.φπ₀ (w, d_w)` is the sum of these characters at
  `(w, d_w)`, and the paired part is the increment by definition.

So `value ω w = trace λ(X.factors.φπ₀)(w)`.

## One change of basis: `StarCuspidalTrace.conjugate`

Equal traces give one matrix for all Weil elements at once, by complete
reducibility.

* `inflate` extends `λ(φ)` to the parameter `(w, x) ↦ λ(φ)(w)` on
  `W × SL₂`, trivial on `SL₂`. It is semisimple on Weil elements by
  `wdWeil_semisimple` and continuous by `wdWeil_continuous`. Its entries
  are constant, hence polynomial, in the `SL₂` coordinates.
* `CompleteReducibilityStatement` makes the inflations of `λ(φ_{ψ₀})` and
  `λ(φπ₀)` semisimple representations. They have equal characters, so
  `GaloisRepresentation.QuadraticFrobeniusPatching.equiv_of_character_eq`
  gives an equivalence of representations between them.
* Let `g` be the matrix of this equivalence in the standard bases.
  Evaluated at `(w, 1)`, the intertwining property says
  `g * λ(φ_{ψ₀})(w) = λ(φπ₀)(w) * g` for every `w`. This is
  `JacquetGamma.Infinitesimal X.factors`.
