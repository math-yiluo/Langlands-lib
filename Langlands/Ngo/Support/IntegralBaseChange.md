# Base change for the integral of an endomorphism

`IntegralBaseChangeStatement` gives a base change identity for
`actionIntegral`. It isolates the compatibility of integration in the
parameter with passage to a fibre, as needed for the cap operation in
Ngô, *Le lemme fondamental pour les algèbres de Lie*, §§7.4.2–7.4.3,
printed pp. 117–118.

Work on separated finite type schemes over a field of prime characteristic
other than $\ell$, with bounded constructible complexes of
$\overline{\mathbf Q}_\ell$-modules. Let $g:G\to S$ be smooth of relative
dimension $d$ and $f:X\to S$ any morphism. Write $Z=G\times_S X$ with
projections $p:Z\to G$ and $q:Z\to X$. Take an endomorphism $a$ of
$g^*A$ and an endomorphism $b$ of $q^*f^*A$. Suppose $p^*a$ corresponds
to $b$ under the pullback comparison $p^*g^*A\simeq q^*f^*A$.

Let $H_g=g_!\mathbf1_G(d)[2d]$ and similarly for $H_q$. For any
identification of the two Tate sources on $Z$ satisfying
`IsRelativeTraceComparison`, let $u:f^*H_g\to H_q$ be the associated
`relativeHomologyMap`. Then the pullback of the integral $I_g(a)$,
precomposed with the tensor comparison, equals $I_q(b)(u\otimes 1)$
as a map $f^*H_g\otimes f^*A\to f^*A$.

This is a consequence of compatibility of the projection formula with
compact base change and the specified normalization for the smooth
traces. The assertion applies to pullback endomorphisms prior to any
identification with an action of a group on a family.
