# Proof of the regrouping of the centered strings by weight

`Langlands.Endoscopy.TwistedGL.weightGrouping` proves
`WeightGroupingStatement` (module `Langlands.Endoscopy.TwistedGL.WeightGrouping`)
for every p-adic field $F$, every block shape $B$, every `Strings B`, every
family `Series` of smooth representations $\tau_{ij}$ and every block $i$.
No property of the $\tau_{ij}$ is used.

The setting is §3.3, pp. 66–69, of Atobe, Gan, Ichino, Kaletha, Mínguez and
Shin, *Local intertwining relations and co-tempered A-packets of classical
groups*, arXiv:2410.13504v3, `agikms-2410-13504-v3-pdf`, SHA-256
`7aef44234d64dd4ba0099989d20ad945b4d692287da4d29cff289862b2945b23`. There the
terms $\tau_{ij}|\det|^{s_{jk}}$ of the centered strings are grouped into one
product for each distinct exponent. The proof below shows that this grouping
is induction in stages, once the terms are read in a suitable order of weakly
decreasing exponents. The route is the implemented Lean proof; it does not
follow a written argument of the source.

Throughout, fix the block $i$ and write $\mathrm{fine}$ for the list `fine i`
of the terms in string order, $L$ for the decreasing list `levels i` of
distinct doubled weights, and $\mathrm{flat}$ for the consecutive list
`(rows i).flatten (levelRefinement i)` of the weight blocks subdivided into
their terms.

## The sorting permutation

`fineLevel k` is the index $a$ with $L(a)$ equal to the doubled weight of the
fine index $k$; it exists because $L$ enumerates the set of these weights
(`levels_fineLevel`). By `mem_atLevel`, $k$ lies in `atLevel i a` exactly when
its doubled weight is $L(a)$, so every fine index lies in `atLevel` of
`fineLevel k` and of no other level (`mem_atLevel_fineLevel`,
`fineLevel_eq_of_mem`).

`levelPairEquiv` is the resulting bijection between pairs $(a,m)$, with $m$ a
position in the block `levelRefinement i a`, and fine indices: it sends
$(a,m)$ to the $m$-th element of `atLevel i a` in increasing order
(`levelIndex`), and $k$ back to `fineLevel k` together with the position of
$k$ in its level. Composing with the inverse of
`BlockShape.flattenBlockEquiv`, which identifies positions of
$\mathrm{flat}$ with such pairs, gives `flatToFine`, a bijection from the
positions of $\mathrm{flat}$ to those of $\mathrm{fine}$. In particular both
lists have the same length (`flatten_levelRefinement_length`), and
`weightOrder` is `flatToFine` read on `Fin (fine i).length` through this
equality. It is the permutation $r$ of the statement: it sends a position in
the order grouped by weight to the corresponding position in string order.
`fineLevel_flatToFine` records that the level of `flatToFine q` is the outer
block of $q$ in $\mathrm{flat}$.

## Weakly decreasing exponents

For a term $k=(j,l)$ of a string of degree $d_j$, the centered exponent of
`firstParameter` is $0+s_{jl}=(d_j-1)/2-l$, while its doubled weight is
$d_j-1-2l$. Hence the exponent is half the doubled weight, which is
`rowWeights i (fineLevel k)` (`firstParameter_eq_rowWeights`).

`levels_antitone` shows that $L$ is antitone: it is the increasing
enumeration `orderIsoOfFin` of the support composed with `Fin.rev`. For
positions $q\le q'$ of $\mathrm{flat}$, their outer blocks satisfy
$a\le a'$ by `BlockShape.flattenOuter_mono`, so $L(a')\le L(a)$. Together with
`fineLevel_flatToFine` and `firstParameter_eq_rowWeights`, this shows that the
real parts of the exponents read through `weightOrder` decrease weakly
(`weightOrder_antitone`).

## Identifying the data of the two inductions

The target of the statement is the normalized induction over
`permutedShape (fine i) r⁻¹` with blocks `permutedBlocks r⁻¹ ρ` and exponents
`permutedParameter r⁻¹ s`. The proof compares these three data with those of
the induction over $\mathrm{flat}$:

- `weightOrder_shape_eq`: $\mathrm{flat}$ equals
  `permutedShape (fine i) r⁻¹`. By `BlockShape.ext_of_size` it suffices to
  compare sizes; after `inv_inv`, the size at $q$ on both sides is the
  dimension of the summand of the fine index `flatToFine q`.
- `weightOrder_params_heq`: the exponents `rowWeights` of the outer block
  plus the inner exponent $0$ agree, after the cast along this equality, with
  the centered exponents read through $r$. This is
  `firstParameter_eq_rowWeights` at `flatToFine q` combined with
  `fineLevel_flatToFine`, assembled by `params_heq_of_cast`.
- `weightOrder_blocks_heq`: the family
  `Parabolic.flattenedSmoothFamily` of the factors `levelSeries` of the weight
  blocks agrees, after the cast, with `firstBlocks` of `repeatedSeries` read
  through $r$. At $q$ both sides are $\tau_{ij}$ for the summand $j$ of
  `flatToFine q`; this is assembled by `blocks_heq_of_cast`.

Here `levelSeries i F τ a` lists the representations $\tau_{ij}$ of the
terms of level $a$ in the order of `levelIndex`, so that `weightBlocks` is the
normalized product induction of `levelSeries` at level $a$.

## Assembling the isomorphism

`zeroExponentIso` identifies `segmentFactor X 0` with $X$: the real power
character with exponent $0$ is trivial (`realPowerCharacter_zero`) and the
twist by the trivial character is the identity (`Langlands.Clifford.twist_one`).
Applying `normalizedProductInductionFunctor` to these isomorphisms on each
factor gives `weightBlockIso`: each weight block is isomorphic to the twisted
product induction of its `levelSeries` with all real exponents $0$.

The isomorphism of the statement is `SmoothRep.mkIso` of the composite of
three equivalences of representations:

1. `yEquiv` writes the product of the weight blocks twisted by `rowWeights`
   as the induced representation over `rows i` with complex exponents
   `rowWeights`.
2. `refinementSourceEquiv`, with outer exponents `rowWeights`, inner exponents
   $0$ and the isomorphisms `weightBlockIso`, is induction in stages: it
   identifies this with the induction over $\mathrm{flat}$ of
   `flattenedSmoothFamily` with exponent `rowWeights` of the outer block plus
   $0$ at each position.
3. `inducedCast`, applied to `weightOrder_shape_eq`, `weightOrder_blocks_heq`
   and `weightOrder_params_heq`, transports this to the induction over
   `permutedShape (fine i) r⁻¹` of the terms and exponents read through $r$.

Together with `weightOrder_antitone` this provides the witness $r$ and the
isomorphism required by `WeightGroupingStatement`. The declaration uses only
the axioms `propext`, `Classical.choice` and `Quot.sound`.
