# Proof of regularity after central translation

`leviRegularShift` factors the cocharacter $\chi$ through the representative
$j:M\to G$ of its centralizer. All points of $M$ commute with the
cocharacter after mapping to $G$, and cancellation of $j$ on test schemes
proves centrality of the factor $\psi$.

The proof of `regularOfToral` uses the point itself as a rational point of
its full centralizer. If the centralizer is a torus, restrict each matrix
representation to this torus and evaluate after extension to an algebraic
closure. `SemisimplePoints.isSemisimple_of_isMultiplicativeType` gives the
required semisimplicity. This is the same representation argument as for
`CentralTorus.semisimple_embed` in `Descent.JordanPart`.

Multiplication by $\psi(t)$ preserves the full centralizer in $M$, by
cancellation on each test scheme. The representing groups are therefore
isomorphic and torality transfers, proving regularity in $M$ for every $t$.

For the ambient group, `representIntersection` identifies the image of the
full centralizer of $x$ in $M$ with the intersection of $j(M)$ and the
centralizer of $j(x)$ in $G$. This follows by reflecting commutation through
the monomorphism $j$. By `genericLeviCentralizer` this intersection is the
full centralizer of $j(\psi(t)x)$ for all but finitely many $t$. Uniqueness
of representatives transfers torality to that centralizer, and the same
toral argument proves ambient strong regularity.
