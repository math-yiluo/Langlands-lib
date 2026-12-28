# Choosing an ordinary Jordan block

In Arthur, *A stable trace formula II. Global descent formulas*, §1,
pp. 11–16, ordinary Jordan decomposition uses the unipotent distributions
of a connected centralizer up to local component action. The ambient
distribution spaces and regular orbital normalizations follow *A stable
trace formula I. General expansions*, §1, pp. 15–19, and §5.
`GermTransport.BlockInput.block` constructs the vectors over one
semisimple class, including the nonorbital vectors, in those spaces.

## Inputs

Fix ordinary germ transport \(R\) on a Jordan slice, an ambient
part \(p\) and a semisimple class \(c\). The conditions in `BlockInput`
are as follows.

* The ordinary orbit of the semisimple lift is \(c\). Conjugation on
  the component tests is compatible with the unipotent family.
* Each unipotent coordinate has an extension in the original subspace
  over \(c\) in \(p\). On tests with equal regular germs this extension
  agrees with that coordinate.
* Each old invariant vector in the block agrees on such tests with
  some linear combination of unipotent coordinates.
* Each prescribed orbital vector there agrees on such tests with an
  individual unipotent coordinate, with the specified normalization.

The last two conditions differ for nonorbital distributions. In
particular the old nonorbital vectors need not be transports of
individual basis elements. The extension, descent and orbital matching
properties are local inputs. This construction does not prove the
analytic existence of matching test spaces.

## Construction

The extension of a unipotent coordinate is unique as an ambient form
because each ambient test admits a matching germ. Every transported
form therefore lies in the old block space. Conversely, `span_transport`
transports a linear combination of unipotent coordinates into the span
of the transported forms. Uniqueness applied to the descent of each
old vector gives the reverse inclusion. This is `BlockInput.span`.

Choose the forms indexed by distinct local rational orbits as in
`TransportedBasis`. They are independent, have the required span and
contain the specified orbital vectors by the final input. They thus
give a `DistributionBasis.Block`.

`Block.install` retains the original vectors in all other blocks.
More generally, `BlockInput.basisOn` works for every simultaneous
assembly having the chosen block at \((p,c)\). Indeed, `Block.assemble`
preserves all orbital integrals, hence the same lifts and measures
give the regular normalization. Ordinary and stable regular forms
are unchanged, so matching and transported linear forms are unchanged
as well. `ordinary_range_of_blocks` identifies the family in the new
basis with the full set of transports. This proves `BasisOn`, and the
orbit correspondence in `JordanLabels` applies. `BlockInput.installed`
specializes the result to installation in just one block.
