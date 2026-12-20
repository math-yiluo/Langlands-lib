# Change of frame for conjugate integral actions

This construction isolates the change of frame in Ngô, *Le lemme fondamental
pour les algèbres de Lie*, §3.5, Proposition 3.5.1 and Lemmas 3.5.3–4,
pp. 43–45. It works over a commutative coefficient ring and uses the
framed torsor description of the affine Grassmannian.

For maps $\theta:J\to G$ and $\varphi:H\to G$ over the disc, an isomorphism
$e:J\to H$ and an integral section $r$ of $G$, `Conjugates` means
$$
r\theta(j)=\varphi(e(j))r
$$
on all scheme points. With the inverse conjugating section and inverse
isomorphism the same condition holds in reverse. The loop `sectionLoopAt`
is obtained by restriction to the puncture after changing the coefficients.

`Framed.IntegralAction.conjugate` leaves the underlying torsor alone,
multiplies its frame by $r$, and restricts the integral action along
$e^{-1}$. To check the new frame, pull the displayed equality back to
points over the test disc and use commutation of the old action with $G$.
In frame coordinates the action is by the inverse of the image of the
acting element, as required for the diagonal quotient convention.

`SpringerDatum.DetectedBy` says that an integral action with the specified
frame formula suffices for existence of a Springer section. The reverse
implication is `SpringerDatum.Extends`. Assuming both implications for
the two data, `Conjugates.fibreIso` constructs an isomorphism of their
section functors by translation. Inverse translations cancel on all
framed torsor classes, and restriction of $r$ commutes with coefficient
maps. The construction is conditional on the two characterizations and
on integral conjugacy.
