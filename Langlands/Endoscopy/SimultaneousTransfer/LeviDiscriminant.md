# Moving determinants in twisted parabolic descent

`leviDiscriminant` proves `LeviDiscriminantStatement` from
[LeviCoordinates](LeviCoordinates.md). Work over a nonarchimedean local
field $F$ of characteristic zero with the parabolic $P$, Levi $M$,
unipotent radical $U$ and compatible twisted charts given there.
For $y\in M(F)$ satisfying `L.Toral y`, write $B$ and $D$ for the
adjoint differentials at $j(y)$ and $y$ on $\mathfrak g$ and
$\mathfrak m$, and $A$ for the differential of `L.action y` on
$\mathfrak u$. With the residue-normalized absolute value, the formula is

$$
 D^{\widetilde G}(j(y))^{1/2}
 =D^{\widetilde M}(y)^{1/2}\,|\det A|_F^{1/2}\,
    |\det(1-A^{-1})|_F .
$$

This is the determinant calculation for the normalization of orbital
integrals in Mœglin–Waldspurger, *Stabilisation de la formule des traces
tordue*, vol. 1, I.2.4 p. 34 and the Levi comparison in I.3.1 pp. 56–57
(`moeglin-waldspurger-2016-twisted-stabilization-1`, PDF SHA-256
`2caeb9f86b89c55698bddaae60350c5dc69407bf9b694284302d0dbc90206f9d`).
The Haar change of variables is a separate assertion,
`LeviJacobianStatement`. See [ParabolicIntegral](ParabolicIntegral.md)
for the test integral convention.

## The quotient paired with the radical

Write $m$ and $i$ for the inclusions of $\mathfrak m$ and $\mathfrak u$
in $\mathfrak g$ and $K$ for the Killing form on $\mathfrak g$.
The key exact sequence in `grading_exact` is

$$
 0\longrightarrow\mathfrak m\oplus\mathfrak u
 \xrightarrow{(m,i)}\mathfrak g
 \xrightarrow{q}\mathfrak u^*\longrightarrow 0,
 \qquad q(X)(v)=K(i(v),X).
$$

The [Levi cocharacter](../../GroupScheme/Rational/LeviCocharacterLieWeights.md)
identifies the two images with the zero and strictly positive weight
spaces, respectively. The integral weight spaces span $\mathfrak g$
and are independent as eigenspaces of $\operatorname{ad} H$, where
$H$ is the tangent vector of the cocharacter. Thus the first map is
injective. Invariance of $K$ gives $(r+s)K(X_r,X_s)=0$ on weight
vectors, so the nonnegative part lies in $\ker q$.

The Lie algebra of the connected reductive group has central radical.
Hence the [opposite weight pairing](../Weighted/LeviKillingPairingProof.md)
separates the positive part from zero by pairing it with the negative
part. In particular $v\mapsto K(i(v),-)$ is injective, which gives
surjectivity of $q$ by finite-dimensional duality. Conversely, subtract
the nonnegative part of any vector in $\ker q$. What remains has
strictly negative weights and pairs trivially with all positive weights.
Applying the same separation lemma to $-H$ makes this remainder zero.
This proves exactness even when $K$ is degenerate on the centre.

## Actions and fixed vectors

The chart identity $j(y)=i_M(y)z$, with $i_M$ the group inclusion,
and compatibility of the twist at $z$ give `levi_square` by naturality
of inner automorphisms. Differentiating this square and `L.square y`
gives $Bm=mD$ and $Bi=iA$. The differential of the inverse radical
automorphism is $A^{-1}$. Since $B$ is a Lie algebra automorphism it
preserves $K$, and hence

$$
 q(BX)(v)=K(Bi(A^{-1}v),BX)=q(X)(A^{-1}v).
$$

Thus the quotient action is contragredient to $A$. This computation
requires no choice of a $B$-stable opposite unipotent subgroup.

In `radical_injective`, if $Av=v$ then $i(v)$ is fixed by $B$.
By [FixedTangent](FixedTangent.md) it lies in the Lie algebra of
the neutral ambient centralizer, which is a torus by the ambient
part of `L.Toral y`. On the dual-number test scheme the corresponding
point therefore belongs both to this torus and to $U$. A unipotent
subgroup and a subgroup of multiplicative type have trivial intersection
as subgroup functors. The point is the identity, so $i(v)=0$ and $v=0$.
Only the neutral ambient centralizer is used here.

It follows that $1-A^{-1}$ is also injective, hence surjective, so
its dual is injective. Every $B$-fixed vector maps to zero under $q$.
Within $\mathfrak m\oplus\mathfrak u$ the fixed vectors are exactly
$\ker(1-D)\oplus 0$. Thus $\ker(1-B)=m(\ker(1-D))$.

## Determinants on the moving quotients

Write $\Delta(T)$ for `movingDet T`, the determinant of $1-T$ induced
on the quotient by $\ker(1-T)$. For an equivariant short exact
sequence, `detModuloKernel_exact` divides the first two spaces by
the kernels of their endomorphisms when the last endomorphism is
injective. Exactness survives because the middle kernel is contained
in the first space and pulls back to the first kernel. Then `det_exact`
multiplies the determinants on the invariant subspace and the quotient,
identifying each map by conjugation.

Apply this to $1-B$ in the sequence above. The
[product formula](../Weighted/LeviDiscriminantProof.md) splits the
first determinant since $1-A$ is injective. The last determinant
equals that of $1-A^{-1}$ by invariance under duality. This gives
`movingDet_factor`,

$$
 \Delta(B)=\Delta(D)\det(1-A)\det(1-A^{-1}).
$$

Finally, `sqrt_factor` uses $1-A=-A(1-A^{-1})$. The sign disappears
under the absolute value, giving
$|\Delta(B)|_F=|\Delta(D)|_F\,|\det A|_F\,|\det(1-A^{-1})|_F^2$.
Taking the nonnegative real square root leaves one full factor
`L.jac y` and the square root of `L.modulus y`. The asserted equality
uses their images in $\mathbb C$.
