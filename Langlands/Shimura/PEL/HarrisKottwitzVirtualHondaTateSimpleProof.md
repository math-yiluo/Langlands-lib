# A virtual twist with self-centralizing field action

`virtualSimpleAction` starts with the faithful action of the similitude field on the virtual twist supplied by `virtualSimilitudeAction`. The generator is nonzero since its value in the division algebra is a unit. The field is totally complex since it extends the totally complex center.

Use the local witness from `VirtualReferenceConditions` in `virtualRegularFieldNorm`. Regularity converts its matching norm into a cyclic norm in the scalar extension of the similitude field. The rational algebra structures on the field as a subalgebra and as a field agree by uniqueness.

The smooth connected geometric abelian scheme has a relative dimension $d$. Applying `virtualPadicCommutant` gives a faithful representation of the extended centralizer over $\mathbb Q_p$ of dimension $2d$. Now `virtualMultiplicityOne` gives the required virtual factor, with the same period and with the generator acting by virtual Frobenius.
