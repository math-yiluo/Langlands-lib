# Holomorphic Jacquet families for tempered GL blocks: the proof

This module proves `Langlands.Endoscopy.GenericIntertwining.BlockModels.JacquetExistence`
(stated in `BlockJacquetStatement`) as the theorem `BlockModels.jacquetExistence`. The
statement is the holomorphic Jacquet integral of AGIKMS, *Local intertwining relations and
co-tempered A-packets of classical groups*, arXiv:2410.13504v3, §1.8, p. 27, on standard block
induction over a nonarchimedean `PadicField`, restricted to the affine parameter lines used in
§2.1, pp. 36–38. The proof follows the usual outline: the Jacquet integral converges absolutely
when the parameter is far enough in the positive chamber, it is nonzero on a section supported
in the open cell, and it continues to an entire family. The continuation is obtained here from
Whittaker multiplicity one in the compact model, by averaging with the inverse Whittaker
character over large compact subgroups of the upper unipotent group.

## The family

At each parameter `s`, `exists_jacquetFunctional` (module `BlockJacquetProof.Extension`) gives a
Whittaker functional `Ω s` for `entrywiseCharacter ψ.complex N` on
`(standard F B).ind (leviAction F B π s)` that equals the Jacquet integral
`∫ cellIntegrand F B π μ ψ ω s f` on every section `f` whose Jacquet integrand is integrable for
the measure of `jacquetCell F B μ`. The proof of `jacquetExistence` takes `Ω` by choice from this
statement, one functional for every parameter, so the same family serves all parameter lines.

## Declarations

- `extendParameterEquiv_comp_apply F B π a b c f`: transport in the compact picture from `a` to
  `b` and then to `c` equals transport from `a` to `c`.
- `compactRestriction_source_symm_of_flat F B π hf z`: for a family `f` of standard sections
  along a parameter map `r` that is `Flat` for `maximalCompact F.canonicalTopologicalData N`, the
  compact restrictions of `(source F B π (r z)).symm (f z)` do not depend on `z`.
- `flat_source_extendParameterEquiv F B π r v`: for `v` in the induced model at parameter `0`,
  the family `z ↦ source F B π (r z) (extendParameterEquiv π 0 (r z) v)` is flat.
- `eq_source_extendParameterEquiv_of_flat F B π hf z`: every flat family has this form, with
  `v` the transport to `0` of `(source F B π (r 0)).symm (f 0)`.
- `exists_flat_lift F B π r f₀`: every section at `r 0` is the value at `0` of a flat family.
- `jacquetFamily_of_extends F B π ψ μ hπ ω hω0 hω Ω hΩ`: under the hypotheses of
  `JacquetExistence`, any family `Ω` of Whittaker functionals that agrees with the Jacquet
  integral wherever the integrand is integrable is a `JacquetFamily F B π ψ μ ω Ω`.
- `jacquetExistence : JacquetExistence.{u, v}`.

## Proof of `jacquetFamily_of_extends`

*Normalization.* `exists_normalizedCellSection` (module `BlockJacquetProof.CellSection`) gives a
section `b` of the induced model at parameter `0` whose transport to every parameter `t` has an
absolutely convergent Jacquet integral equal to `1`. Hence
`(Ω t).val (source F B π t (extendParameterEquiv π 0 t b)) = 1` for every `t`, and in
particular `Ω t` is nonzero (field `nonzero`).

*Analyticity.* Let `r` be an analytic parameter map (for the field `analytic`,
`r z = s + parameter d z`, whose coordinates are `s i + d i * z`) and `f` a flat family. Pull
`Ω (r z)` back along `source F B π (r z)` with `functionalsComap` to a Whittaker functional
`L z` on `induced F.canonicalTopologicalData B π (r z)`. By the normalization
`L z (extendParameterEquiv π 0 (r z) b) = 1`, so `L z ≠ 0`, and `ker_le_relations` (module
`BlockJacquetProof.Multiplicity`, Whittaker multiplicity one for the induced representation of
generic tempered blocks) shows that the kernel of `L z` is the span of the relations
`u · v - χ(u) v`. These are the hypotheses of
`Langlands.NormalizedIntertwining.analyticAt_flatWhittaker`, applied with the open-kernel
statement `isOpen_ker_entrywiseCharacter` and the compact exhaustion
`RankinSelberg.TwoBlockDeformation.unipotentExhaustion F N` of the upper unipotent group. It
shows that `z ↦ L z (extendParameterEquiv π 0 (r z) v)` is analytic for every fixed `v`. By
`eq_source_extendParameterEquiv_of_flat` the scalar `(Ω (r z)).val (f z)` is of this form, so it
is analytic on all of `ℂ`.

*Agreement with the integral.* Fix `s` and a direction `d` with strictly decreasing real parts.
`exists_integrable_jacquet` (module `BlockJacquetProof.Convergence`) gives a real `c` such that
the Jacquet integrand of every section is integrable whenever `c < Re(s' i - s' j)` for all
`i < j`. Let `A` be the set of `z` for which `s + parameter d z` satisfies these inequalities.
It is open, as a finite intersection of strict inequalities between continuous functions, and
it contains every sufficiently large real `t`: for `i < j` the real part of
`(s + parameter d t) i - (s + parameter d t) j` equals `Re(s i - s j) + t (Re d i - Re d j)`
with `Re d i - Re d j > 0`. On `A` every integrand is integrable, so `Ω` equals the integral
there with absolute convergence. The remaining fields of `JacquetCell.Continues`, with
`S = Set.univ`, are compactness and openness of `maximalCompact`, the Iwasawa decomposition
`exists_parabolic_mul_maximalCompact`, and `exists_flat_lift`.

## Proof of `jacquetExistence`

Choose `Ω s` by `exists_jacquetFunctional` for every `s` and apply `jacquetFamily_of_extends`.
