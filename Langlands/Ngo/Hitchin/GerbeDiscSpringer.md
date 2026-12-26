# The local Springer action at a mark of a Higgs family

Ngô, *Le lemme fondamental pour les algèbres de Lie*, §3.3, pp. 41–42
and §4.15.1, pp. 84–86, relates local Springer fibres and their Picard
action to a global Higgs fibre. This module gives the action comparison
on objects of the groupoids of modifications in specified coordinates.

`DiscFrames.pairPoint_value` is a calculation for an arbitrary span
with a quotient object on one leg and a modification on the other.
The transition respects the two fields. Projecting that identity to the
original field space by `QuotientObject.restrict_fst` and evaluating
at `punctureLift` gives the reference value at the punctured frame. This
argument uses only the transition in the modification.

Take a smooth separated curve over a perfect field and an algebra over
that field. Fix finitely many closed marks with disc coordinates, a
parameter, a reference Higgs pair and stabilizer evaluation. At a mark
`x` use the coefficient algebra `atPoint X x R` over the residue field.
For loop coordinates `c` and a comparison of fields `Y : c.Fields D`,
`DiscProduct.springerSectionAt` composes the field on the chosen disc
with `Y.map`. Its value follows from `pairPoint_value` and `Y.reference`.
`springerAt` applies the fibre criterion to this section. `picardAt`
reads the local Picard modification in the coordinates `c`, using the
open section of the unit torsor. These constructions read the respective
factors separately.

For the action take affine flat groups locally of finite presentation,
an affine characteristic map, a gerbe presentation on an open containing
the preimage of the chosen regular semisimple locus and a parameter
landing in that locus off the marks. Let `N` be the result of
`localAction` for `gerbeFrames` on the tuples `(L, M)`. Use the
comparison `gerbeActionAt` and its proved `gerbeActionAt_apply` formula.
With the local twisting group flat, the field space separated and
`D.Fixes θ`, `gerbe_twistSection` identifies the descended section
with `springerSectionAt` of `N` by uniqueness. With the two local
groups affine, the local twisting group commutative and locally of
finite presentation, `TwistedTorsorStatement` and `D.Extends θ`,
`gerbe_springerAt` specializes `Fields.springer_smul` to give

\[
  \operatorname{picardAt}_x(L)\cdot\operatorname{springerAt}_x(M)
    = \operatorname{springerAt}_x(N).
\]

The Springer points agree with those computed using direct realizations
because the underlying framed torsors are the same. The comparison is
conditional on the coordinate and field data and makes no assertion of
bijectivity or representability.
