# Descent of the polarization to the abelian quotient

`Langlands.Ngo.Support.geometricTatePolarization` proves
[`GeometricTatePolarizationStatement`](GeometricTatePolarization.md).
Write \(V\) for the Tate space with \(\overline{\mathbf Q}_\ell\)
coefficients. Let \(q:G\to A\) be a geometric Chevalley quotient with
affine kernel \(R\), and set \(p=V(q)\). By
[`geometricChevalleyTate`](../../AbelianScheme/GeometricChevalleyTateProof.md),
\[
  \operatorname{im}(V(R)\to V(G))=\ker p,\qquad
  p\circ\beta=\mathrm{id}_{V(A)}
\]
for some linear section \(\beta\). Thus the radical condition in
`IsTatePolarizationAt` becomes \(\ker\omega=\ker p\), where
\(\ker\omega\) is the left radical.

## Descent along a split surjection

The linear algebra lemma `alt_descends_iff` works over any field.
Suppose \(\omega\) is alternating and \(\ker\omega=\ker p\). Define
\[
  b(u,v)=\omega(\beta u,\beta v).
\]
This form is alternating. For each \(x\), the difference
\(\beta p x-x\) lies in \(\ker p\), so
\(\omega(\beta p x,y)=\omega(x,y)\). Interchanging the arguments by
alternation gives the same identity in the second variable. Hence
\(b(p x,p y)=\omega(x,y)\).

If \(b(u,-)=0\), then \(\omega(\beta u,y)=b(u,p y)=0\) for all \(y\).
Thus \(\beta u\in\ker p\) and \(u=p\beta u=0\). Alternation gives
vanishing of the right radical as well. Any other pairing with the
same pullback has value \(\omega(\beta u,\beta v)\) at \((u,v)\),
so the descended form is unique and independent of the section.

Conversely, if \(\omega\) is the pullback of a nondegenerate alternating
form \(b\), it is alternating and vanishes on \(\ker p\) in the first
variable. If \(\omega(x,-)=0\), then \(b(p x,v)=\omega(x,\beta v)=0\)
for every \(v\). Nondegeneracy forces \(p x=0\), giving the reverse
inclusion. On the finite-dimensional space \(V(A)\), nondegeneracy
is equivalent to perfectness.

## Independence of the quotient

Given another quotient \(r:G\to B\),
[`chevalleyQuotientUniqueness`](../../AbelianScheme/GeometricChevalleyInvarianceProof.md)
gives an isomorphism \(e:A\to B\) with \(e\circ q=r\).
`CommGroupScheme.tateSpaceMap_comp` transports this factorization to
Tate spaces by functoriality of the rational Tate map and extension of
scalars. It follows that \(\ker V(q)\subseteq\ker V(r)\). Exchanging the
quotients gives equality. `exists_hasRelativeDimension_of_field`
supplies the dimension witness needed to apply `geometricChevalleyTate`
to \(B\) as well. Exactness now identifies the two affine Tate images
with the same subspace of \(V(G)\).

This proves the criterion on a single geometric fibre in Ngô Bảo Châu,
*Le lemme fondamental pour les algèbres de Lie*, Publ. Math. IHÉS **111**
(2010), §7.1.4, pp. 111–112, using the uniqueness discussed in §7.1.5.
The étale-local existence of a pairing on the relative Tate sheaf is a
separate condition. The registered source is
`ngo-2010-fundamental-lemma-published`
(SHA-256 `63ca68fc7eb1cc3797faeec044869838da310248be7332c47a1fd19ffc809309`).
