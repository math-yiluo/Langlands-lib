# Averaging over the real cover centre

This is an internal change of variables for the degree-two real matching
problem. Write $E$ for the local arithmetic cover, $Z$ for its centre and
$F$ for the completion. Given characters $\xi,\eta$ satisfying
`ArchPowerCharacters`, let $s(a)$ be `kpInfiniteScalarLift` of $a\in F^\times$.
For a continuous positive spin radial function $u$, `realScalarIntegrand` is
$$
(a,y)\longmapsto u(s(a)y)\,\xi(aI).
$$

For prescribed Borel Haar measures on $F^\times$ and $Z$,
`exists_realCentreAverage` gives a single $d>0$ such that for every such
$u$ and every $y$ projecting to positive determinant,
$$
\int_Z d\,u(zy)\,\eta(z)\,dz=\int_{F^\times}u(s(a)y)\,\xi(aI)\,da.
$$
The scalar integrand is jointly continuous on $F^\times\times E$.

The maps are the cover projection on $Z$ and $a\mapsto a^2 I$. They have
finite kernels. Character compatibility supplies central lifts of all scalar
squares. Over each square any other central lift differs by a coefficient,
whose character cancels against the inverse character of $u$. This proves
agreement of the two integrands on the fibre product for every $y$.
Joint continuity descends through the open surjective second projection
of the fibre product, times the identity on $E$. For positive $y$ the
first integrand vanishes outside the open preimage of the scalar squares
by `archCentreProj_mem_iff`. The Haar comparison `exists_kpTraceFibreScale`
therefore gives the stated integral formula.
