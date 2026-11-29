# The cyclic cuspidal fibre over a totally complex lower field

`CyclicCuspidalFiberAt` is the existing cyclic cuspidal fibre
assertion at a fixed cyclic extension \(E/F\) of number fields.
For two actual cuspidal classes at \(F\) with supplied spectral
presentations, equality of the residue-degree powers gives a
finite-order determinant twist between the classes by a character
trivial on the idele-class norm image. The two presentations and
the two fields have independent universes.

`CyclicCuspidalFiberTCStatement` asserts this over every totally
complex lower field with compact additive adelic quotient. It
keeps the actual spectral attachment and the cofinite residue-degree
condition of `CyclicCuspidalFiberStatement`.

The fibre argument is Arthur–Clozel, *Simple Algebras, Base Change,
and the Advanced Theory of the Trace Formula*
(`arthur-clozel-1989-base-change`, SHA-256
`c2e47ee562810367ebcacd3f1c242eda40b9e78b271668e36d99ce31001f9a19`),
Chapter III, Theorem 3.1, printed p. 201 (PDF p. 215). The partial
pair inputs are in §2, printed p. 200 (PDF p. 214). The fieldwise
form allows the boundary nonvanishing and partial order at one
over the lower field to supply the analytic premises.
