# Coordinates for the tensor product of two total cochain complexes

Let \(K\) and \(L\) be bicomplexes of modules over a commutative ring \(R\),
with both cochain directions graded by \(\mathbb N\) (`ComplexShape.up ℕ`).
In total degree \(n\), the tensor of the two total complexes
`mapBifunctor (K.total up) (L.total up) (curriedTensor _) up` has one
summand \(K^{p,a}\otimes_R L^{q,b}\) for each quadruple \((p,a,q,b)\) of
nonnegative integers with \(p+a+q+b=n\). There are finitely many such
quadruples (`finiteTotalCochainIndex`: a pair of natural numbers with a given
sum is determined by its first entry), so the tensor product distributes over
the two finite families of bidegrees.

`tensorTotalCochainCoordinates` is the resulting linear equivalence from the
degree-\(n\) term to the family indexed by `DoubleTotalCochainIndex n`, after
regrouping the index \(((p,a),(q,b))\) as \(((p,q),(a,b))\)
(`regroupDoubleTotalCochainIndex`, an involution). The coordinate at a
regrouped index is multiplied by the Koszul sign \((-1)^{aq}\) for moving the
second degree \(a\) of \(K\) past the first degree \(q\) of \(L\).
`tensorTotalCochainCoordinates_ι_tmul` states that an included pure tensor
\(x\otimes y\) with \(x\in K^{p,a}\) and \(y\in L^{q,b}\) goes to the single
regrouped coordinate \((-1)^{aq}\,x\otimes y\).

## Iterated totals

For a bicomplex \(B\) and a family of bicomplexes \(C_m\), suppose given
linear equivalences \(e_{k,m}\colon B^{k,m}\cong \operatorname{Tot}(C_m)^k\)
identifying each term of \(B\) with a term of a row total, and splittings
\(F_{p,q,m}\) of each term \(C_m^{p,q}\) as a product indexed by the pairs with
sum \(m\). `iteratedTotalCochainCoordinates` takes the coordinates of
\(\operatorname{Tot}(B)^n\) in the two totalizations and then the splittings;
`iteratedTotalCochainCoordinates_ι_ι_single` computes it on a summand
included first in its row total and then in the total of \(B\)
(`iteratedTotalCochainInclusion`).

When the splittings are by tensors, \(F_{p,q,m}\colon C_m^{p,q}\cong
\prod_{a+b=m}K^{p,a}\otimes_R L^{q,b}\), the composite
`tensorToIteratedTotalEquiv` is a linear equivalence in each degree \(n\) from
the degree-\(n\) term of the tensor of the two totals to
\(\operatorname{Tot}(B)^n\). By `tensorToIteratedTotalEquiv_ι_tmul`, it sends
the included tensor \(x\otimes y\) of \(x\in K^{p,a}\) and \(y\in L^{q,b}\)
to \((-1)^{aq}\) times the inclusion of any \(z\in C_{a+b}^{p,q}\) whose only
\(F\)-coordinate is \(x\otimes y\) at \((a,b)\), included at the inner
bidegree \((p,q)\) and the outer bidegree \((p+q,a+b)\).
