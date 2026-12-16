# Action of the regular field on the two rational frames

For an object identified with a virtual reference, `VirtualReference.fieldAction`
conjugates the reference field action by the given rational identification.
If the identification intertwines Frobenius and the algebra, the field
generator acts as virtual Frobenius and the centre acts by the given algebra
action. On a rational centralizer point this recovers the morphism of
`centralizerAut`.

`FrobeniusEvaluation.tate` computes the result on the rational Tate module.
An evaluation of a field element at the away entry acts on the right in the
chosen away comparison. The proof uses the Frobenius and algebra equations
of the comparison on the two generators. Addition follows by linearity,
and for products the commutativity of the field lets us reverse the order
of composition to obtain a right action. The inverse morphism acts by the
inverse coordinate by functoriality of the Tate realization.

`FrobeniusEvaluation.crystal` gives the corresponding formula on period
covectors. Evaluate at the ordered norm of the twisted entry. Right
multiplication on a vector in the frame then gives the covector obtained
by precomposing with the Dieudonné pullback of the field element. For the
generator, `virtualLatticeNorm` shows that a full period of the arithmetic
operator cancels right multiplication by the norm. The descent equation of
the crystal comparison gives the desired identity. Central scalars commute
with every vector in the algebra, and the additive and multiplicative steps
use `VirtualDatum.pullAction`. The period in this formula is the degree of
the comparison extension.

These are consequences of the defining rules of `FrobeniusEvaluation` and
the frame identities, with no integral lattice condition on the comparisons.
