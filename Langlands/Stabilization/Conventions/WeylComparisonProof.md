# From a trailing coefficient to the quotient determinant

`weylComparison` proves `WeylComparisonStatement` of
[WeylComparison](WeylComparison.md). The conventions are those recorded
there: Arthur, *A stable trace formula I*, §1, printed p. 15
(`arthur-stable-trace-formula-I`, SHA-256
`16d531cfb5fec53364b51b35fa2fa63b333d768f393af9b486393261179b17cb`),
and Mœglin–Waldspurger, vol. I, I.1.3, printed p. 5 and I.2.4, printed
pp. 34–35 (`moeglin-waldspurger-2016-twisted-stabilization-1`, SHA-256
`2caeb9f86b89c55698bddaae60350c5dc69407bf9b694284302d0dbc90206f9d`).
The proof is linear algebra on the differentials
$T_x=d(\operatorname{Int}(x)\circ\theta)$ acting on the Lie algebra
$\mathfrak g$; it does not follow a printed argument.

## The identity twist

For $\theta=\mathrm{id}$, `adjointDifferential (Iso.refl G) x` is the
differential of `Iso.refl G ≪≫ G.innerIso x`, that is of the inner
automorphism of $x$. `Lie.targetMapLinear_innerIso` identifies it with
the adjoint action of the constant point of $x$, which is definitionally
`adjoint G F (toUnit _ ≫ x)`, the endomorphism used by
`Langlands.Stabilization.Geometric.weylPolynomial`. Both
`chartDiscriminant (Iso.refl G) x` and `weylDiscriminant hG x` are then,
by definition, the trailing coefficient of the characteristic polynomial
of $\operatorname{Ad}(x)-I$. They agree at every rational point, singular
or not, with no nonvanishing hypothesis.

## The twisted semisimple point

`ArchOrbital.discriminant`, proved in `ArchOrbitalProof`, gives
`chartDiscriminant θ s = movingDet (adjointDifferential θ s)` and
`movingDet (adjointDifferential θ s) ≠ 0`. It combines
`TwistedSemisimple.movingDet_ne_zero`, which uses the connected reductive
group and the finite geometric outer order of $\theta$, with
`ArchOrbital.trailing_moving`. The latter is the following computation. For an
endomorphism $S$ of a finite-dimensional space $V$, put
$K=\ker(I-S)$ and let $q$ be the map induced by $S-I$ on $V/K$. The
restriction of $S-I$ to $K$ vanishes, so factoring the characteristic
polynomial along $K$ gives
\[
 \det((1+t)I-S)=t^{\dim K}\det(tI-q).
\]
The constant term $\det(-q)$ of the second factor is the determinant
induced by $I-S$ on $V/K$, which is `movingDet S`. When it is nonzero it
is the trailing coefficient.

For $\sigma$ = `Lie.targetEquiv (adjointAt θ s) F`,
`twistedDiscriminant F σ` is definitionally the same determinant as
`movingDet (adjointDifferential θ s)`: both are the determinant induced by
$I-T_s$ on $\mathfrak g/\ker(I-T_s)$. The same equation therefore gives
the second identity, and the nonvanishing of the chart discriminant
follows by rewriting.

## Points with a commuting nilpotent difference

The private lemma `charpoly_add` states that if endomorphisms $A$ and $N$
of a finite-dimensional space commute and $N^n=0$, then $A+N$ and $A$
have the same characteristic polynomial. It is proved by induction on
$n$, simultaneously for all finite-dimensional spaces. For $n=0$ the
hypothesis says that the identity vanishes, so $N=0$. In the successor
step $K=\ker N$ is stable under $A$, because $A$ commutes with $N$, and
under $N$. The restrictions of $A+N$ and of $A$ to $K$ coincide. On
$V/K$ the maps induced by $A$ and $N$ still commute, and the map induced
by $N$ has vanishing $n$-th power because $N^n$ maps $V$ into $\ker N$.
Factoring both characteristic polynomials along $K$ with
`FiniteRepresentation.charpoly_eq_charpoly_restrict_mul_charpoly_mapQ`,
the restriction factors agree and the quotient factors agree by the
induction hypothesis.

Take $A=T_s-I$ and $N=T_x-T_s$. They commute because $T_x$ and $T_s$
commute, and $A+N=T_x-I$. So $T_x-I$ and $T_s-I$ have the same
characteristic polynomial, and the chart discriminant at $x$ equals the
one at $s$, which is `movingDet (adjointDifferential θ s)`.

## The local square roots

Over a nonarchimedean local field, rewrite the chart discriminant at $x$
as `movingDet (adjointDifferential θ s)`. By definition
`sqrtDiscriminant θ s` is `sqrtMovingDet (adjointDifferential θ s)`, the
complex cast of the nonnegative real square root of
`LocalField.residueNormalizedAbsoluteValue F` applied to this
determinant. `twistedDiscriminantFactor F σ` is the same square root
applied to `twistedDiscriminant F σ`, which is definitionally the same
determinant. Both equalities therefore hold by `rfl`.
