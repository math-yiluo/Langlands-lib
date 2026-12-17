# Common elliptic parameters and equality of descent Jacobians

`Langlands.Endoscopy.Weighted.ellipticParameters` proves
[`EllipticParametersStatement`](EllipticParameters.md). The diagram supplies
`Compatible` and `CenterProduct`. The first hypothesis relates the spaces,
Levi maps and ellipticity tests. The second gives the product of fixed centres
for complementary spaces. Constructing these data from dual groups lies
outside the statement.

The argument follows J.-L. Waldspurger, *À propos du lemme fondamental pondéré
tordu*, §6.3, pp. 161–164, (4)–(15), and the determinant comparison on p. 170
(`waldspurger-2009-twisted-weighted-fl`, SHA-256
`dd496bd6ad951eae5585496abe3d46ecff353f4ba1888c4400ac5ad39cc9a647`).
The two nonvanishing conditions corresponding to the rows of (14) are (11)
and (12). The ellipticities (9) and (10) identify the spaces in the two rows.

## The two splittings

Write $K^*=R\cap K^\perp$ for the complement relative to the space $R$ given by `aR`.
For $Z\le M,L$, both $M^*$ and $L^*$ lie in $Z^*$.
`GMFamily.measureFactor_ne_zero_iff` therefore identifies nonvanishing of
`GMFamily.dDescent M Z R L` with the direct sum $M^*\oplus L^*=Z^*$.
In the barred row take `aM`, `aG` and `aL L` for $M,Z,L$ respectively.
In the epsilon row take `aM`, `aGs q` and `aε q A` instead.

For the barred row all three spaces lie in $R$. Relative complementation
is involutive there by `Submodule.orthogonal_inf_orthogonal_inf_of_le`.
Since $(M+L)^*=M^*\cap L^*=0$, we get $M+L=R$. Taking the relative
complement of $M^*+L^*=Z^*$ gives $M\cap L=Z$.
Whenever both ellipticities hold, `aG = aGs q` and
`aL L = aε q (forward q L)`. Substitution makes the two `dDescent`
expressions identical, including their Euclidean measures.

## Inverting the epsilon map

For $(q,A)$ in `J`, let $L$ be `backward q A`. The section equality gives
`forward q L = A`, so the two inclusions for the Levi maps give
`aL L = aε q A`. This proves barred ellipticity. The Jacobian equality
transfers the nonvanishing in `J` to the barred row, giving a pair in
`Common`. Applying `eJ` returns $(q,A)`. In the other direction, a pair in
`Common` already satisfies barred ellipticity, so the recovered barred Levi
has the original space. Injectivity of `aL` recovers the Levi itself.

## Lifting and counting a barred fibre

Fix $(L,p)$ in `I`. The complementary spaces above allow `CenterProduct`
to be applied at $L$. Thus every target translation is $g\tau(z)$ for
$g$ in the target stabilizer and $z$ a source translation. The factor $g$
disappears in the target quotient, giving a lift of $p$ under `project`.

For **every** such lift $q$, barred ellipticity places `aGs q` inside both
`aM` and `aL L`. Their intersection is `aG`, which is contained in `aGs q`.
This proves twisted ellipticity. Equality of Jacobians now gives the last
nonvanishing. Consequently adjoining $L$ identifies the entire projection
fibre with the fibre of `eI` at $(L,p)$.

Let $U,V$ be the source stabilizer and translation group, and let $U'$ be
the target stabilizer. Fix a lift $x$ and put $H=\tau^{-1}(U')\cap V$.
Sending a second lift $y$ to $x^{-1}y$ in the source quotient identifies the
projection fibre with the image of $H$ modulo $U$. Indeed, writing the two
lifts as classes of $sa$ and $sb$ gives the translation $a^{-1}b$ in $V$.
The projections agree exactly when $\tau(a^{-1}b)\in U'$. Cancellation gives
injectivity, and multiplying $x$ by the class of any $z\in H$ gives the
inverse construction. Applying `Subgroup.relIndex_ker` to the quotient map
with kernel $U$ gives `fiberIndex` as the `Nat.card` of this image.

This count accommodates infinite fibres, for which both numbers are zero.
If `J` is finite, injectivity of `eJ` makes `Common` finite. Each fibre of
`eI` is then finite and nonempty by surjectivity, so its index is nonzero.
