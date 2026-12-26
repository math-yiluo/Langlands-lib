# Transverse sections on diagonal models of fixed degree

Let $E$ be a root induction for the finite group $\Gamma$, and let $r>1$ be prime to the local characteristic and divisible by $|\Gamma|$. Suppose the ambient Weyl group order is a unit. If the residue field has more than $r|D.I|$ elements, `DiagonalModel.exists_fixedDegree` gives a diagonal model for $E$ with $[K:k]=c=3r\varphi(r)$. Here $D.I$ indexes the ambient roots. Use the degree-$c$ unramified stage and twist of `DiagonalTwist.exists_fixedDegree`. Over its residue fields the size bound gives the regular and auxiliary data by `RegularData.exists_extension`. Recover the relative degree of the coefficient fields from their cardinalities.

Fix the jet index $N$ and a section degree $m$ satisfying
$$m\ge c(r-1)+N+2,\qquad m\ge N+2+r.$$
`DiagonalModel.exists_transverse` gives a bound on the residue cardinality depending only on $E,r,N,m$. Above it, on any model of this relative degree, each liftable jet has a solution in degree $m$ satisfying `Transverse` for the chosen tame resultant. This condition asks for representatives on the first chart for which the reduced discriminant has only simple intersections off the marked fibres, in the sense of `SimpleSections` over the specified universe of test fields. At every such zero both the branch product and the derivative along the chart direction are nonzero.

Indeed liftability gives an initial solution in some degree. Apply `DiagonalPencil.exists_simpleSections` with the same open conditions and with
$$d=\max(m|W_S|, |D.I|),$$
where $W_S$ is the Weyl group of the endoscopic root datum. The homogeneous generator bound `degree_le_card` bounds each section degree by $d$. The reduced discriminant in these generator coordinates has total degree at most the number of ambient roots and is squarefree by the resultant identities. This supplies all the inputs to the uniform perturbation theorem, independently of the initial solution and the chosen finite fields.
