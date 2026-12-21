# Applying the scalar criterion on each splitting

`starTests` proves [`StarTestsStatement`](StarTests.md) under the results in
`StarLemmas` and the data of `StarStage`. It produces one scalar test for each
inducing occurrence. Only the passage from these tests to the action in an
arbitrary splitting requires multiplicity freeness of the ambient packet.

First restrict `PacketInput` to the group of the stage. If it equals the
original group, rewrite by that equality. In strictly smaller degree the
original lower-degree clause gives the relations for all parameters of the
stage, hence for its tempered parameters. It also gives the relations in every
still smaller degree by transitivity. Unpacking the key and substituting its
extension for the table field makes `StarPathsAt` supply second countability
and the diagram hypotheses on this same table.

Fix an inducing occurrence $z$. Apply [the reduction](StarReduction.md) with
the given realization, the selection and existence results, the good-part
reduction and the packet induction. The stage supplies the packet comparisons
and the alternatives for an empty or nonempty bad part. The result is a
selection `U` with summand `U.s` and the [scalar equation](StarEquation.md)
`U.X.Equation`. Take the column `C` from `stage.paths z U` for this very
selection. Its paired map is `U.paired` by definition, so `U.diagram C.maps rfl`
gives `StarAt` at $(z,\mathrm{U.s})$ with the original indices `N`.

The last implication of [the diagram criterion](StarDiagram.md) now turns
`U.X.Equation` into `StarTest C.maps`. This test includes the specialization
on the selected standard module, the equation and a regular value $c$ at zero
of the Artin quotient for which the two paths satisfy
$$
 M.\mathrm{paired}(M.\mathrm{vertical}(v))
 = c\,M.\mathrm{vertical}(M.\mathrm{top}(v)),\qquad M=\mathrm{C.maps}.
$$
Together with `StarAt` these witnesses give `HasStarTests`. For each splitting
`S` with indices `N`, apply [the summand comparison](StarSummand.md) under
multiplicity freeness. It gives `Distinguished`, the prescribed character
action of `p.flipAll` on one summand for each $z$.

This is the application of Corollary 6.5.2 (pp. 118–119) with the scalar
calculation of §§7.1–7.6 (pp. 119–137) in Atobe, Gan, Ichino, Kaletha,
Mínguez and Shin, *Local intertwining relations and co-tempered A-packets of
classical groups*, arXiv:2410.13504v3. The reduction and diagram results
remain hypotheses, and the passage to all summands is separate.
