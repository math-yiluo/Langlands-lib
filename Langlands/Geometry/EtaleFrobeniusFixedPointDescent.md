# Finite field descent for points in the Frobenius correspondence

`frobeniusFixedPointDescent` constructs a point of the closed model over the
extension of degree `j` of its finite base field. It takes a point fixed by a
lift of the `j`-th power of Frobenius and an embedding of the degree `j`
extension into the field of the geometric point. The returned point is over
the finite base field. Extending it along the supplied embedding recovers the
projection of the original point.

Naturality of cardinality-power Frobenius makes the projected point fixed under
precomposition by the field Frobenius power. The image of the supplied embedding
contains every element fixed by that power, by the root calculation for
`X^(q^j) - X`. The proof applies `Scheme.exists_specMap_algebraMap_comp_eq` to
this subfield and transports the result along the embedding's isomorphism onto
its image. Faithful flatness of the field extension gives epimorphy of its
spectrum map. This lets the structure equation descend from the geometric point.

The fixed-point calculation is the one in Mumford's *Abelian Varieties*, 2nd
ed., §21, pp. 204–205 (`mumford-1974-abelian-varieties-2nd-ed`, SHA-256
`5ed7f41883ecdf8304c5e9f6543bf22614150502575ebbe1d413c9fd2ceddeb6`). The
module uses it for the `fixedPoints` definition of the étale Frobenius
correspondence and the supplied field embedding.

The scheme descent theorem and `frobeniusAlgHom_pow_apply` come from
`TraceFormula/FibreModel.lean` and `TraceFormula/FixedPoint.lean` in
weil-conjectures at commit `a25955cde4f85f67bef3149a6efc3efe20c22132`.
