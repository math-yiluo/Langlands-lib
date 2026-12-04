# The finite part of a direct division zeta test

In the proof of Corollary 13.8 of Godement and Jacquet, *Zeta Functions
of Simple Algebras*, LNM 260 (1972), printed pp. 180–181, the global test
is a restricted tensor product: local tests at finitely many places and
the indicator of an integral lattice at all other finite places. This
module describes the finite part of such a test when the local tests at
a finite set `S` of finite places are indicators of compact open sets of
units. It identifies the part of its support where the absolute value of
the reduced norm equals one. Here `A` is a finite-dimensional algebra
over the number field `F`, `G` is the unit group scheme
`FiniteAlgebraUnits.groupScheme (Module.finBasis F A)`, `Gf` is the
finite adelic group of points of `G`, and `y_p` denotes the component of
`y ∈ Gf` at the finite place `p`.

## Definitions

- `finiteZetaLocalValue F A p g` is the unit of `F_p ⊗_F A`
  corresponding to `g ∈ G(F_p)`.
- Fix `r`, isomorphisms `t p : F_p ⊗_F A ≃ M_{r+1}(F_p)` for `p ∉ S`, and
  subsets `L p ⊆ G(F_p)` for `p ∈ S`. `finiteZetaTestLocus F A S r t L` is
  the set of `y ∈ Gf` with `y_p ∈ L p` for `p ∈ S` and with `t p (y_p)`
  an integral matrix for `p ∉ S`.
- For open subgroups `U p ⊆ G(F_p)`, `finiteZetaUnitLocus F A S L U` is
  the set of `y ∈ Gf` with `y_p ∈ L p` for `p ∈ S` and `y_p ∈ U p` for
  `p ∉ S`.

## Results

- `finiteZetaLocalValue_openEmbedding`: `finiteZetaLocalValue F A p` is an
  open embedding of `G(F_p)` into `F_p ⊗_F A` with its module topology.
  `isCompact_finiteZetaLocalValue_preimage`: the preimage of a compact set
  of units is compact.
- `measurableSet_finiteZetaTestLocus`: if every `L p` is closed, the test
  locus is closed, hence Borel measurable.
- `finiteZetaUnitLocus_properties`: suppose each `U p` is compact, the
  family `U` is uniformly integral (`IsUniformlyIntegral`), every adelic
  point lies in `U p` for all but finitely many `p`, and each `L p` is
  open, compact and contains `1`. Then the unit locus is open, compact
  and contains `1`.
- `finiteZetaTestLocus_norm`: suppose `U p = integralOpenSubgroup A p r (t p)`
  for `p ∉ S`, the preimage of `GL_{r+1}(𝒪_p)` under the chart of `t p`,
  and the local reduced norm has absolute value one on each `L p`. Then
  `|Nrd(y)| ≤ 1` on the test locus, and `y` lies in the unit locus if
  and only if it lies in the test locus and `|Nrd(y)| = 1`. Here `|Nrd|`
  is `reducedNormAbs F A`, and `A` is assumed central simple for this
  result and the next one.
- `finiteZetaTestLocus_coefficient`: under the same hypotheses, let `f` be
  a function on `Gf` equal to `1` on the unit locus, and let `b` be `f`
  times the indicator of the test locus. Then `|Nrd(y)| ≤ 1` whenever
  `b(y) ≠ 0`, and `b` restricted to `{|Nrd| = 1}` is the indicator of the
  unit locus.
- `restrictedTensor_directZetaProduct`: let `C p` be subsets of
  `F_p ⊗_F A` and `φ p` the local Schwartz–Bruhat functions equal to their
  indicators, for `p ∈ S`, and let `L p` be the preimage of `C p` under
  `finiteZetaLocalValue`. Suppose that for `p ∉ S` the matrix `t p (x)` is
  integral exactly when the coordinates of `x` in the base change of
  `Module.finBasis F A` are integral. Let `ΦR`, `ΦC` be archimedean
  Schwartz tests. Then at the adelic unit corresponding to an adelic point
  `a`, the global restricted tensor test `restrictedTensor` built from
  `ΦR`, `ΦC` and the row tests of the `φ p` equals
  `infiniteZetaTestProduct F A ΦR ΦC (a_∞)` times the indicator of the
  test locus at the finite component of `a`.

## Proof

The value map is the composition of the place chart with the open
inclusion of the units into the algebra. The test locus is an
intersection of preimages of closed sets: the sets `L p` and the closed
sets of integral matrices. The unit locus is open because the tail
condition `y_p ∈ U p` for all `p ∉ S` defines an open set when every
adelic point satisfies it at almost all places (`isOpen_tail`). It is
compact as the image of a compact box of adelic points (`isCompact_box`,
which uses the compactness of the `U p` and uniform integrality). On the test locus each
local absolute value is at most one: at `p ∈ S` by hypothesis, at
`p ∉ S` by `finiteReducedNormAbs_le_one_of_chartIntegral`. The global
value is the product of the local ones, so it is at most one, with
equality exactly when every local value is one
(`reducedNormAbs_ofFinite_le_one_iff_eq_one`). By the same chart result,
at `p ∉ S` this means `y_p ∈ U p`. For the product formula, the global
row coordinates at `p` are the basis coordinates of the local value of
`a_p`. Hence the integrality condition of the restricted tensor is the
integrality condition of the test locus, the row tests at `p ∈ S` are
the indicators of `L p`, and the archimedean factor is
`infiniteZetaTestProduct` by `infiniteZetaTestProduct_eq_row`.
